"""Source-only Lean 4.37 replay, axiom audit, statement-mutation suite,
and negative-control checker for Mm.CubicParity ({Challenge,Main}.lean).

Scope: checks ONLY the local finite strict-contraction step in
`writeup/cubic-parity.md` §6.

Runs strictly single-threaded (1 CPU, no concurrent Lean processes),
writing `.olean` outputs only to a fresh TemporaryDirectory with
`lean/mm/.lake/build/lib/lean` excluded from `LEAN_PATH`.
"""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile
import time

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

TOP = Path(__file__).resolve().parents[2]
PROJ = TOP / "lean" / "mm"
WRITEUP = TOP / "README.md"
ENV = dict(os.environ, LEAN_NUM_THREADS="1")
ENV.pop("LEAN_PATH", None)

MODS = ["Mm.CubicParity.Challenge", "Mm.CubicParity.Main"]
KEYS = [
    "CubicParity.strict_contraction_shift",
    "CubicParity.strict_contraction",
    "CubicParity.strict_contraction_no_abs",
    "CubicParity.strict_contraction_nonvacuous",
    "CubicParity.IsMarkov.toShiftMarkov",
    "CubicParity.nonconstant_iff_not_exists_const",
]
STD = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_RE = re.compile(
    r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|unsafe|opaque|"
    r"extern|macro|syntax|elab|notation|run_cmd|initialize|csimp|ofReduceBool|"
    r"trustCompiler|set_option|partial|skipKernelTC|sorryAx)\b"
)


def axset(body: str) -> set[str]:
    names = [x.strip() for x in body.split(",") if x.strip()]
    if not names or not set(names) <= STD:
        raise RuntimeError(f"Unexpected axiom list: {body!r}")
    return set(names)


def test_axiom_parser() -> None:
    assert axset("propext,\n Classical.choice,\n Quot.sound") == STD
    assert axset("propext, Quot.sound") == {"propext", "Quot.sound"}
    for bad in (
        "propext,\nsecretExtra",
        "propext, Classical.choice, Quot.sound, sorryAx",
        "",
        "   ",
    ):
        try:
            axset(bad)
        except RuntimeError:
            continue
        raise AssertionError(f"Invalid axiom list accepted: {bad!r}")
    print("[Gate 4a] Axiom parser self-test PASS (accepted valid lists, rejected 4 invalid lists).", flush=True)


def run_cmd(*cmd: str, env: dict[str, str] | None = None, stdin: str | None = None, cwd: Path = PROJ) -> tuple[int, str]:
    p = sp.run(
        [str(c) for c in cmd],
        env=ENV if env is None else env,
        input=stdin,
        text=True,
        capture_output=True,
        cwd=cwd,
    )
    return p.returncode, p.stdout + p.stderr


def call_ok(*cmd: str, env: dict[str, str] | None = None, stdin: str | None = None, check_axioms: bool = True) -> str:
    rc, msg = run_cmd(*cmd, env=env, stdin=stdin)
    if rc != 0 or "sorryAx" in msg or "declaration uses" in msg or "error:" in msg:
        raise RuntimeError(f"Command failed ({rc}): {cmd}\n{msg[-2000:]}")
    if check_axioms:
        for decl, axs in re.findall(r"'([^']*)' depends on axioms: \[([^\]]*)\]", msg):
            assert axset(axs) <= STD, (decl, axs)
    return msg


def scan_forbidden(name: str, source: str) -> None:
    lines = source.splitlines()
    if name == "Mm.CubicParity.Challenge":
        for idx, line in enumerate(lines, 1):
            if re.match(r"^\s*#", line):
                raise RuntimeError(f"Unexpected #-command in Challenge.lean:{idx}: {line}")
        filtered = source
    else:
        kept = []
        for line in lines:
            if re.fullmatch(r"#print axioms [A-Za-z0-9_.]+", line.strip()):
                continue
            kept.append(line)
        filtered = "\n".join(kept)
    m = FORBIDDEN_RE.search(filtered)
    if m:
        raise RuntimeError(f"Forbidden token {m.group(0)!r} found in {name}")


def check_statement_mutations(lean: list[str]) -> None:
    code = r"""
import Mm.CubicParity.Main

namespace AuditScope

/-- Independent raw-primitive restatement of the linear Markov strict-contraction theorem
(no references to `CubicParity` definitions in the statement). -/
example {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (T : (ι → ℝ) → (ι → ℝ)) (f : ι → ℝ)
    (hpos : ∀ i, 0 < μ i)
    (hsum : ∑ i : ι, μ i = 1)
    (hadd : ∀ g h i, T (fun j => g j + h j) i = T g i + T h i)
    (hsmul : ∀ (c : ℝ) (h : ι → ℝ) i, T (fun j => c * h j) i = c * T h i)
    (hone : ∀ i, T (fun _ => 1) i = 1)
    (hmean : ∀ h, (∑ i : ι, μ i * T h i) = ∑ i : ι, μ i * h i)
    (hnn : ∀ h, (∀ i, 0 ≤ h i) → ∀ i, 0 ≤ T h i)
    (hB : ∀ u v : ι → ℝ,
      (10 : ℝ) ^ 6 *
        (∑ i : ι, μ i * |T (fun j => u j * v j) i - ∑ j : ι, μ j * (u j * v j)| ^ 3) ^ 2 ≤
      (∑ i : ι, μ i * u i ^ 2) ^ 3 * (∑ i : ι, μ i * v i ^ 6))
    (hf0 : ∀ i, 0 ≤ f i)
    (hf3 : (∑ i : ι, μ i * f i ^ 3) = 1)
    (hnc : ∃ i j : ι, f i ≠ f j) :
    (∑ i : ι, μ i * |T (fun j => f j ^ 2) i| ^ 3) < 1 :=
  CubicParity.strict_contraction ι μ T f
    ⟨hpos, hsum⟩ ⟨hadd, hsmul, hone, hmean, hnn⟩ hB hf0 hf3 hnc

/-- Independent raw-primitive restatement of the shift-invariance form. -/
example {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (T : (ι → ℝ) → (ι → ℝ)) (f : ι → ℝ)
    (hpos : ∀ i, 0 < μ i)
    (hsum : ∑ i : ι, μ i = 1)
    (hshift : ∀ h i, T (fun j => h j - 1) i = T h i - 1)
    (hmean : ∀ h, (∑ i : ι, μ i * T h i) = ∑ i : ι, μ i * h i)
    (hnn : ∀ h, (∀ i, 0 ≤ h i) → ∀ i, 0 ≤ T h i)
    (hB : ∀ u v : ι → ℝ,
      (10 : ℝ) ^ 6 *
        (∑ i : ι, μ i * |T (fun j => u j * v j) i - ∑ j : ι, μ j * (u j * v j)| ^ 3) ^ 2 ≤
      (∑ i : ι, μ i * u i ^ 2) ^ 3 * (∑ i : ι, μ i * v i ^ 6))
    (hf0 : ∀ i, 0 ≤ f i)
    (hf3 : (∑ i : ι, μ i * f i ^ 3) = 1)
    (hnc : ∃ i j : ι, f i ≠ f j) :
    (∑ i : ι, μ i * |T (fun j => f j ^ 2) i| ^ 3) < 1 :=
  CubicParity.strict_contraction_shift ι μ T f
    ⟨hpos, hsum⟩ ⟨hshift, hmean, hnn⟩ hB hf0 hf3 hnc

end AuditScope
"""
    call_ok(*lean, "--stdin", stdin=code)
    mutations = [
        ("drop strict mass positivity", "0 < μ i", "0 ≤ μ i"),
        ("weaken probability sum", "∑ i : ι, μ i = 1", "∑ i : ι, μ i ≤ 1"),
        ("weaken 10^6 constant", "(10 : ℝ) ^ 6", "(10 : ℝ) ^ 5"),
        ("mutate u exponent", "u i ^ 2", "u i ^ 4"),
        ("mutate v exponent", "v i ^ 6", "v i ^ 4"),
        ("weaken E f^3 = 1", "(∑ i : ι, μ i * f i ^ 3) = 1", "(∑ i : ι, μ i * f i ^ 3) ≤ 1"),
        ("drop f >= 0", "(hf0 : ∀ i, 0 ≤ f i)", "(hf0 : True)"),
        ("drop Nonconstant", "(hnc : ∃ i j : ι, f i ≠ f j)", "(hnc : True)"),
        ("strengthen conclusion to < 1/2", "|T (fun j => f j ^ 2) i| ^ 3) < 1", "|T (fun j => f j ^ 2) i| ^ 3) < 1 / 2"),
        ("drop preserves_mean", "(hmean : ∀ h, (∑ i : ι, μ i * T h i) = ∑ i : ι, μ i * h i)", "(hmean : True)"),
    ]
    for label, src, dst in mutations:
        assert src in code, f"Mutation anchor missing: {src}"
        mutated = code.replace(src, dst)
        rc, msg = run_cmd(*lean, "--stdin", stdin=mutated)
        if rc == 0 or "type mismatch" not in msg.lower():
            raise RuntimeError(f"Mutation {label!r} did not fail with type mismatch (rc={rc}):\n{msg[-1200:]}")
    print(f"[Gate 6] Raw-primitive statement fidelity PASS; {len(mutations)} statement mutations rejected with type mismatch.", flush=True)


def run_negative_controls(lean_base: list[str], lean_warn_err: list[str], libs: list[Path], prefix: Path) -> None:
    # Control A: sorry injection
    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp)
        src_dir = td / "src" / "Mm" / "CubicParity"
        out_dir = td / "out" / "Mm" / "CubicParity"
        src_dir.mkdir(parents=True)
        out_dir.mkdir(parents=True)
        shutil.copy2(PROJ / "Mm/CubicParity/Challenge.lean", src_dir / "Challenge.lean")
        main_src = (PROJ / "Mm/CubicParity/Main.lean").read_text()
        anchor = "theorem strict_contraction_shift (ι : Type*) [Fintype ι] :\n    StrictContractionShift ι := by"
        end_anchor = "/-- Main finite strict-contraction theorem for linear Markov operators. -/"
        i = main_src.index(anchor) + len(anchor)
        j = main_src.index(end_anchor, i)
        sorry_src = main_src[:i] + "\n  sorry\n\n" + main_src[j:]
        (src_dir / "Main.lean").write_text(sorry_src)

        neg_env = dict(ENV)
        neg_env["LEAN_PATH"] = os.pathsep.join(map(str, [td / "out", *libs, prefix / "lib/lean"]))

        # Challenge compiles
        call_ok(
            *lean_warn_err, "-R", str(td / "src"),
            "-o", str(out_dir / "Challenge.olean"),
            str(src_dir / "Challenge.lean"),
            env=neg_env,
        )
        # Main with sorry MUST fail under -DwarningAsError=true
        rc, msg = run_cmd(
            *lean_warn_err, "-R", str(td / "src"),
            "-o", str(out_dir / "Main.olean"),
            str(src_dir / "Main.lean"),
            env=neg_env,
        )
        assert rc != 0 and "sorry" in msg, f"Control A1 failed: rc={rc}, msg={msg[-800:]}"

        # Without -DwarningAsError=true, Main compiles and axiom check MUST see sorryAx
        rc2, msg2 = run_cmd(
            *lean_base, "-R", str(td / "src"),
            "-o", str(out_dir / "Main.olean"),
            str(src_dir / "Main.lean"),
            env=neg_env,
        )
        assert rc2 == 0 and "sorryAx" in msg2, f"Control A2 failed: rc={rc2}, msg={msg2[-800:]}"
        # Axiom parser must reject the sorryAx output
        m = re.search(r"'CubicParity\.strict_contraction' depends on axioms: \[([^\]]*)\]", msg2)
        assert m is not None
        try:
            axset(m.group(1))
            raise AssertionError("Control A2: sorryAx was not rejected!")
        except RuntimeError:
            pass
    print("[Gate 7a] Negative control A (sorry injection) PASS: rejected by -DwarningAsError and caught as sorryAx.", flush=True)

    # Control B: custom axiom injection
    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp)
        src_dir = td / "src" / "Mm" / "CubicParity"
        out_dir = td / "out" / "Mm" / "CubicParity"
        src_dir.mkdir(parents=True)
        out_dir.mkdir(parents=True)
        shutil.copy2(PROJ / "Mm/CubicParity/Challenge.lean", src_dir / "Challenge.lean")
        main_src = (PROJ / "Mm/CubicParity/Main.lean").read_text()
        anchor = "theorem strict_contraction_shift (ι : Type*) [Fintype ι] :\n    StrictContractionShift ι := by"
        end_anchor = "/-- Main finite strict-contraction theorem for linear Markov operators. -/"
        i = main_src.index(anchor)
        j = main_src.index(end_anchor, i)
        bogus_src = (
            main_src[:i]
            + "private axiom bogus_false : False\n\n"
            + anchor
            + "\n  exact bogus_false.elim\n\n"
            + main_src[j:]
        )
        (src_dir / "Main.lean").write_text(bogus_src)

        # Forbidden-token scan must reject it
        try:
            scan_forbidden("Mm.CubicParity.Main", bogus_src)
            raise AssertionError("Control B1: custom axiom passed forbidden scan!")
        except RuntimeError:
            pass

        neg_env = dict(ENV)
        neg_env["LEAN_PATH"] = os.pathsep.join(map(str, [td / "out", *libs, prefix / "lib/lean"]))
        call_ok(
            *lean_warn_err, "-R", str(td / "src"),
            "-o", str(out_dir / "Challenge.olean"),
            str(src_dir / "Challenge.lean"),
            env=neg_env,
        )
        rc, msg = run_cmd(
            *lean_warn_err, "-R", str(td / "src"),
            "-o", str(out_dir / "Main.olean"),
            str(src_dir / "Main.lean"),
            env=neg_env,
        )
        assert rc == 0 and "bogus_false" in msg, f"Control B2 unexpected: rc={rc}, msg={msg[-800:]}"
        m = re.search(r"'CubicParity\.strict_contraction' depends on axioms: \[([^\]]*)\]", msg)
        assert m is not None
        try:
            axset(m.group(1))
            raise AssertionError("Control B2: bogus_false was not rejected!")
        except RuntimeError:
            pass
    print("[Gate 7b] Negative control B (custom axiom injection) PASS: caught by token scan and axiom check.", flush=True)

    # Control C: false strengthened target in Challenge.lean (< 1/2 instead of < 1)
    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp)
        src_dir = td / "src" / "Mm" / "CubicParity"
        out_dir = td / "out" / "Mm" / "CubicParity"
        src_dir.mkdir(parents=True)
        out_dir.mkdir(parents=True)
        chal_src = (PROJ / "Mm/CubicParity/Challenge.lean").read_text()
        bad_chal = chal_src.replace("|T (fun j => f j ^ 2) i| ^ 3) < 1", "|T (fun j => f j ^ 2) i| ^ 3) < 1 / 2")
        assert bad_chal != chal_src
        (src_dir / "Challenge.lean").write_text(bad_chal)
        shutil.copy2(PROJ / "Mm/CubicParity/Main.lean", src_dir / "Main.lean")

        neg_env = dict(ENV)
        neg_env["LEAN_PATH"] = os.pathsep.join(map(str, [td / "out", *libs, prefix / "lib/lean"]))
        call_ok(
            *lean_warn_err, "-R", str(td / "src"),
            "-o", str(out_dir / "Challenge.olean"),
            str(src_dir / "Challenge.lean"),
            env=neg_env,
        )
        rc, msg = run_cmd(
            *lean_warn_err, "-R", str(td / "src"),
            "-o", str(out_dir / "Main.olean"),
            str(src_dir / "Main.lean"),
            env=neg_env,
        )
        assert rc != 0 and "error:" in msg, f"Control C failed: rc={rc}, msg={msg[-800:]}"
    print("[Gate 7c] Negative control C (false strengthened target < 1/2) PASS: Main.lean fails to compile.", flush=True)

    # Control D: six formal Lean counterexamples showing necessity of dropped hypotheses
    counterexamples = r"""
import Mm.CubicParity.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CubicParityNegControls
open CubicParity

private lemma pow6_nonneg (x : ℝ) : 0 ≤ x ^ 6 := by
  rw [show x ^ 6 = (x ^ 3) ^ 2 by ring]
  exact sq_nonneg (x ^ 3)

private lemma prod_bound_const_E (μ : Bool → ℝ) (hμ0 : ∀ i, 0 ≤ μ i) :
    ProdCenteredBound μ (fun h _ => E μ h) := by
  intro u v
  have hzero : E μ (fun i => |E μ (fun j => u j * v j) - E μ (fun j => u j * v j)| ^ 3) = 0 := by
    simp [E]
  rw [hzero]
  have hu : 0 ≤ E μ (fun i => u i ^ 2) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hμ0 i) (sq_nonneg (u i)))
  have hv : 0 ≤ E μ (fun i => v i ^ 6) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hμ0 i) (pow6_nonneg (v i)))
  have hp : 0 ≤ (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6) :=
    mul_nonneg (pow_nonneg hu 3) hv
  linarith

/-- Dropping `Nonconstant f`: constant `f = 1` gives `E |T(f^2)|^3 = 1`. -/
theorem ce_drop_nonconstant :
    ∃ (μ : Bool → ℝ) (T : (Bool → ℝ) → (Bool → ℝ)) (f : Bool → ℝ),
      FiniteProb μ ∧ IsMarkov μ T ∧ ProdCenteredBound μ T ∧
      (∀ i, 0 ≤ f i) ∧ E μ (fun i => f i ^ 3) = 1 ∧
      ¬ (E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) < 1) := by
  let μ : Bool → ℝ := fun _ => 1 / 2
  let T : (Bool → ℝ) → (Bool → ℝ) := fun h _ => E μ h
  let f : Bool → ℝ := fun _ => 1
  have hμ : FiniteProb μ := ⟨fun _ => by dsimp [μ]; norm_num, by simp [μ]⟩
  refine ⟨μ, T, f, hμ, ?_, prod_bound_const_E μ (fun i => le_of_lt (hμ.pos i)),
    fun _ => by dsimp [f]; norm_num, by simp [E, μ, f], ?_⟩
  · refine ⟨fun g h _ => by simp [T, E]; ring,
            fun c h _ => by simp [T, E]; ring,
            fun _ => by simp [T, E, μ]; norm_num,
            fun h => by simp [T, E, μ],
            fun h hh _ => Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hμ.pos i)) (hh i))⟩
  · have hv : E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) = 1 := by
      simp [T, E, μ, f]
      norm_num
    linarith

/-- Dropping strict positivity `0 < μ i` (allowing `0 ≤ μ i`): `μ = (1, 0)`, `f = (1, 2)` gives `1`. -/
theorem ce_drop_pos_mass :
    ∃ (μ : Bool → ℝ) (T : (Bool → ℝ) → (Bool → ℝ)) (f : Bool → ℝ),
      (∀ i, 0 ≤ μ i) ∧ (∑ i : Bool, μ i = 1) ∧
      IsMarkov μ T ∧ ProdCenteredBound μ T ∧
      (∀ i, 0 ≤ f i) ∧ E μ (fun i => f i ^ 3) = 1 ∧ Nonconstant f ∧
      ¬ (E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) < 1) := by
  let μ : Bool → ℝ := fun b => if b then 0 else 1
  let T : (Bool → ℝ) → (Bool → ℝ) := fun h _ => E μ h
  let f : Bool → ℝ := fun b => if b then 2 else 1
  have hμ0 : ∀ i, 0 ≤ μ i := fun b => by cases b <;> dsimp [μ] <;> norm_num
  refine ⟨μ, T, f, hμ0, by simp [μ], ?_, prod_bound_const_E μ hμ0,
    fun b => by cases b <;> dsimp [f] <;> norm_num,
    by simp [E, μ, f], ⟨true, false, by dsimp [f]; norm_num⟩, ?_⟩
  · refine ⟨fun g h _ => by simp [T, E]; ring,
            fun c h _ => by simp [T, E]; ring,
            fun _ => by simp [T, E, μ],
            fun h => by simp [T, E, μ],
            fun h hh _ => Finset.sum_nonneg (fun i _ => mul_nonneg (hμ0 i) (hh i))⟩
  · have hv : E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) = 1 := by
      simp [T, E, μ, f]
    linarith

/-- Dropping `ProdCenteredBound`: `T = id` with `μ = (7/8, 1/8)`, `f = (0, 2)` gives `8`. -/
theorem ce_drop_prod_bound :
    ∃ (μ : Bool → ℝ) (T : (Bool → ℝ) → (Bool → ℝ)) (f : Bool → ℝ),
      FiniteProb μ ∧ IsMarkov μ T ∧
      (∀ i, 0 ≤ f i) ∧ E μ (fun i => f i ^ 3) = 1 ∧ Nonconstant f ∧
      ¬ (E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) < 1) := by
  let μ : Bool → ℝ := fun b => if b then 1 / 8 else 7 / 8
  let T : (Bool → ℝ) → (Bool → ℝ) := fun h => h
  let f : Bool → ℝ := fun b => if b then 2 else 0
  have hμ : FiniteProb μ := ⟨fun b => by cases b <;> dsimp [μ] <;> norm_num, by simp [μ]; norm_num⟩
  refine ⟨μ, T, f, hμ,
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ hh i => hh i⟩,
    fun b => by cases b <;> dsimp [f] <;> norm_num,
    by simp [E, μ, f]; norm_num,
    ⟨true, false, by dsimp [f]; norm_num⟩, ?_⟩
  have hv : E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) = 8 := by
    simp [T, E, μ, f]
    norm_num
  linarith

/-- Dropping `0 ≤ f i`: `μ = (7/9, 2/9)`, `T = E_μ`, `f = (-1, 2)` gives `(5/3)^3 = 125/27 > 1`. -/
theorem ce_drop_f_nonneg :
    ∃ (μ : Bool → ℝ) (T : (Bool → ℝ) → (Bool → ℝ)) (f : Bool → ℝ),
      FiniteProb μ ∧ IsMarkov μ T ∧ ProdCenteredBound μ T ∧
      E μ (fun i => f i ^ 3) = 1 ∧ Nonconstant f ∧
      ¬ (E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) < 1) := by
  let μ : Bool → ℝ := fun b => if b then 2 / 9 else 7 / 9
  let T : (Bool → ℝ) → (Bool → ℝ) := fun h _ => E μ h
  let f : Bool → ℝ := fun b => if b then 2 else -1
  have hμ : FiniteProb μ := ⟨fun b => by cases b <;> dsimp [μ] <;> norm_num, by simp [μ]; norm_num⟩
  refine ⟨μ, T, f, hμ, ?_, prod_bound_const_E μ (fun i => le_of_lt (hμ.pos i)),
    by simp [E, μ, f]; norm_num, ⟨true, false, by dsimp [f]; norm_num⟩, ?_⟩
  · refine ⟨fun g h _ => by simp [T, E]; ring,
            fun c h _ => by simp [T, E]; ring,
            fun _ => by simp [T, E, μ]; norm_num,
            fun h => by simp [T, E, μ]; ring,
            fun h hh _ => Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hμ.pos i)) (hh i))⟩
  · have hv : E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) = 125 / 27 := by
      simp [T, E, μ, f]
      norm_num
    linarith

/-- Dropping `preserves_mean` (`E (T h) = E h`): shifted constant-expectation operator `T h _ = E ν h`
satisfies linearity, `T 1 = 1`, `nonneg`, and `ProdCenteredBound`, yet `E |T(f^2)|^3 > 1`. -/
theorem ce_drop_preserves_mean :
    ∃ (μ : Bool → ℝ) (T : (Bool → ℝ) → (Bool → ℝ)) (f : Bool → ℝ),
      FiniteProb μ ∧
      (∀ g h i, T (fun j => g j + h j) i = T g i + T h i) ∧
      (∀ c h i, T (fun j => c * h j) i = c * T h i) ∧
      (∀ i, T (fun _ => 1) i = 1) ∧
      (∀ h, (∀ i, 0 ≤ h i) → ∀ i, 0 ≤ T h i) ∧
      ProdCenteredBound μ T ∧
      (∀ i, 0 ≤ f i) ∧ E μ (fun i => f i ^ 3) = 1 ∧ Nonconstant f ∧
      ¬ (E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) < 1) := by
  let p : ℝ := 29701 / 60002
  let q : ℝ := 30301 / 60002
  let μ : Bool → ℝ := fun b => if b then p else q
  let ν : Bool → ℝ := fun b => if b then p + 1 / 100 else q - 1 / 100
  let T : (Bool → ℝ) → (Bool → ℝ) := fun h _ => E ν h
  let f : Bool → ℝ := fun b => if b then 101 / 100 else 99 / 100
  have hμ : FiniteProb μ := ⟨fun b => by cases b <;> dsimp [μ, p, q] <;> norm_num, by simp [μ, p, q]; norm_num⟩
  have hν_pos : ∀ b, 0 ≤ ν b := fun b => by cases b <;> dsimp [ν, p, q] <;> norm_num
  refine ⟨μ, T, f, hμ,
    fun g h _ => by simp [T, E]; ring,
    fun c h _ => by simp [T, E]; ring,
    fun _ => by simp [T, E, ν, p, q]; norm_num,
    fun h hh _ => Finset.sum_nonneg (fun i _ => mul_nonneg (hν_pos i) (hh i)),
    ?_,
    fun b => by cases b <;> dsimp [f] <;> norm_num,
    by simp [E, μ, f, p, q]; norm_num,
    ⟨true, false, by dsimp [f]; norm_num⟩, ?_⟩
  · intro u v
    set x : ℝ := u true * v true
    set y : ℝ := u false * v false
    have hdiff : ∀ i, T (fun j => u j * v j) i - E μ (fun j => u j * v j) = (1 / 100) * (x - y) := by
      intro i
      simp [T, E, μ, ν, x, y]
      ring
    have hE3 : E μ (fun i => |T (fun j => u j * v j) i - E μ (fun j => u j * v j)| ^ 3) =
        |(1 / 100 : ℝ) * (x - y)| ^ 3 := by
      simp_rw [hdiff]
      simp [E, μ, p, q]
      ring
    rw [hE3]
    have hsq6 : (|(1 / 100 : ℝ) * (x - y)| ^ 3) ^ 2 = (1 / 100 : ℝ) ^ 6 * (x - y) ^ 6 := by
      have habs2 : |(1 / 100 : ℝ) * (x - y)| ^ 2 = ((1 / 100 : ℝ) * (x - y)) ^ 2 := sq_abs _
      calc
        (|(1 / 100 : ℝ) * (x - y)| ^ 3) ^ 2
            = (|(1 / 100 : ℝ) * (x - y)| ^ 2) ^ 3 := by ring
        _ = (((1 / 100 : ℝ) * (x - y)) ^ 2) ^ 3 := by rw [habs2]
        _ = (1 / 100 : ℝ) ^ 6 * (x - y) ^ 6 := by ring
    rw [hsq6]
    have hxy6 : (x - y) ^ 6 ≤ 32 * (x ^ 6 + y ^ 6) := by
      have h1 : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x + y)]
      have h2 : ((x - y) ^ 2) ^ 3 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 3 :=
        pow_le_pow_left₀ (sq_nonneg (x - y)) h1 3
      have h3 : (x ^ 2 + y ^ 2) ^ 3 ≤ 4 * ((x ^ 2) ^ 3 + (y ^ 2) ^ 3) := by
        have hpos : 0 ≤ 3 * (x ^ 2 - y ^ 2) ^ 2 * (x ^ 2 + y ^ 2) :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by nlinarith [sq_nonneg x, sq_nonneg y])
        linarith
      nlinarith
    have hu_t : p * u true ^ 2 ≤ E μ (fun i => u i ^ 2) := by
      simp [E, μ]; nlinarith [sq_nonneg (u false), show 0 ≤ q by dsimp [q]; norm_num]
    have hu_f : p * u false ^ 2 ≤ E μ (fun i => u i ^ 2) := by
      simp [E, μ]; nlinarith [sq_nonneg (u true), sq_nonneg (u false),
        show 0 ≤ p by dsimp [p]; norm_num, show p ≤ q by dsimp [p, q]; norm_num]
    have hv_t : p * v true ^ 6 ≤ E μ (fun i => v i ^ 6) := by
      simp [E, μ]; nlinarith [pow6_nonneg (v false), show 0 ≤ q by dsimp [q]; norm_num]
    have hv_f : p * v false ^ 6 ≤ E μ (fun i => v i ^ 6) := by
      simp [E, μ]; nlinarith [pow6_nonneg (v true), pow6_nonneg (v false),
        show 0 ≤ p by dsimp [p]; norm_num, show p ≤ q by dsimp [p, q]; norm_num]
    have hpx : p ^ 4 * x ^ 6 ≤ (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6) := by
      have h1 : (p * u true ^ 2) ^ 3 ≤ (E μ (fun i => u i ^ 2)) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg (by dsimp [p]; norm_num) (sq_nonneg _)) hu_t 3
      have h2 := mul_le_mul h1 hv_t
        (mul_nonneg (by dsimp [p]; norm_num) (pow6_nonneg (v true)))
        (pow_nonneg (le_trans (mul_nonneg (by dsimp [p]; norm_num) (sq_nonneg _)) hu_t) 3)
      have heq : (p * u true ^ 2) ^ 3 * (p * v true ^ 6) = p ^ 4 * x ^ 6 := by dsimp [x]; ring
      linarith
    have hpy : p ^ 4 * y ^ 6 ≤ (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6) := by
      have h1 : (p * u false ^ 2) ^ 3 ≤ (E μ (fun i => u i ^ 2)) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg (by dsimp [p]; norm_num) (sq_nonneg _)) hu_f 3
      have h2 := mul_le_mul h1 hv_f
        (mul_nonneg (by dsimp [p]; norm_num) (pow6_nonneg (v false)))
        (pow_nonneg (le_trans (mul_nonneg (by dsimp [p]; norm_num) (sq_nonneg _)) hu_f) 3)
      have heq : (p * u false ^ 2) ^ 3 * (p * v false ^ 6) = p ^ 4 * y ^ 6 := by dsimp [y]; ring
      linarith
    have hp4_val : (1 / 17 : ℝ) ≤ p ^ 4 := by dsimp [p]; norm_num
    have hx_le : (1 / 17 : ℝ) * x ^ 6 ≤ (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6) :=
      le_trans (mul_le_mul_of_nonneg_right hp4_val (pow6_nonneg x)) hpx
    have hy_le : (1 / 17 : ℝ) * y ^ 6 ≤ (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6) :=
      le_trans (mul_le_mul_of_nonneg_right hp4_val (pow6_nonneg y)) hpy
    have hR0 : 0 ≤ (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6) :=
      le_trans (mul_nonneg (by norm_num) (pow6_nonneg x)) hx_le
    have hconst : (10 : ℝ) ^ 6 * ((1 / 100 : ℝ) ^ 6 * (x - y) ^ 6) = (1 / 1000000 : ℝ) * (x - y) ^ 6 := by
      ring
    rw [hconst]
    linarith [hxy6, hx_le, hy_le, hR0]
  · have hgt : 1 < E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) := by
      simp [T, E, μ, ν, f, p, q]
      norm_num
    linarith

/-- Dropping `T 1 = 1` (equivalently `T (h - 1) = T h - 1`): a linear, mean-preserving,
nonnegative operator satisfying `ProdCenteredBound` can still have `E |T(f^2)|^3 > 1`. -/
theorem ce_drop_map_one :
    ∃ (μ : Bool → ℝ) (T : (Bool → ℝ) → (Bool → ℝ)) (f : Bool → ℝ),
      FiniteProb μ ∧
      (∀ g h i, T (fun j => g j + h j) i = T g i + T h i) ∧
      (∀ c h i, T (fun j => c * h j) i = c * T h i) ∧
      (∀ h, E μ (T h) = E μ h) ∧
      (∀ h, (∀ i, 0 ≤ h i) → ∀ i, 0 ≤ T h i) ∧
      ProdCenteredBound μ T ∧
      (∀ i, 0 ≤ f i) ∧ E μ (fun i => f i ^ 3) = 1 ∧ Nonconstant f ∧
      ¬ (E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) < 1) := by
  let p : ℝ := 29701 / 60002
  let q : ℝ := 30301 / 60002
  let μ : Bool → ℝ := fun b => if b then p else q
  let g : Bool → ℝ := fun b => if b then 1 / p else -(1 / q)
  let T : (Bool → ℝ) → (Bool → ℝ) := fun h b => E μ h * (1 + (1 / 100) * g b)
  let f : Bool → ℝ := fun b => if b then 101 / 100 else 99 / 100
  have hμ : FiniteProb μ := ⟨fun b => by cases b <;> dsimp [μ, p, q] <;> norm_num, by simp [μ, p, q]; norm_num⟩
  have hfac_pos : ∀ b, 0 ≤ 1 + (1 / 100 : ℝ) * g b := fun b => by
    cases b <;> dsimp [g, p, q] <;> norm_num
  refine ⟨μ, T, f, hμ,
    fun h₁ h₂ b => by simp [T, E]; ring,
    fun c h b => by simp [T, E]; ring,
    fun h => by simp [T, E, μ, g, p, q]; ring,
    fun h hh b => mul_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hμ.pos i)) (hh i))) (hfac_pos b),
    ?_,
    fun b => by cases b <;> dsimp [f] <;> norm_num,
    by simp [E, μ, f, p, q]; norm_num,
    ⟨true, false, by dsimp [f]; norm_num⟩, ?_⟩
  · intro u v
    set m : ℝ := E μ (fun j => u j * v j)
    have hdiff : ∀ b, T (fun j => u j * v j) b - m = (1 / 100) * m * g b := by
      intro b; dsimp [T, m]; ring
    have hE3 : E μ (fun b => |T (fun j => u j * v j) b - m| ^ 3) =
        (1 / 100 : ℝ) ^ 3 * |m| ^ 3 * E μ (fun b => |g b| ^ 3) := by
      have hterm : ∀ b, |T (fun j => u j * v j) b - m| ^ 3 =
          ((1 / 100 : ℝ) ^ 3 * |m| ^ 3) * |g b| ^ 3 := by
        intro b
        rw [hdiff b, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
        ring
      simp_rw [hterm]
      simp [E]
      ring
    change (10 : ℝ) ^ 6 * (E μ (fun b => |T (fun j => u j * v j) b - m| ^ 3)) ^ 2 ≤
      (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6)
    rw [hE3]
    have hEg3 : E μ (fun b => |g b| ^ 3) ≤ 9 := by
      have hgt : |g true| = 1 / p := abs_of_nonneg (by dsimp [g, p]; norm_num)
      have hgf : |g false| = 1 / q := by
        dsimp [g, q]
        rw [abs_neg, abs_of_nonneg (by norm_num)]
      simp [E, μ, hgt, hgf]
      dsimp [p, q]
      norm_num
    have hEg3_0 : 0 ≤ E μ (fun b => |g b| ^ 3) :=
      Finset.sum_nonneg (fun b _ => mul_nonneg (le_of_lt (hμ.pos b)) (pow_nonneg (abs_nonneg _) 3))
    have hcs : m ^ 2 ≤ E μ (fun i => u i ^ 2) * E μ (fun i => v i ^ 2) := by
      have hsub : E μ (fun i => u i ^ 2) * E μ (fun i => v i ^ 2) - m ^ 2 =
          p * q * (u true * v false - u false * v true) ^ 2 := by
        simp [m, E, μ]; ring
      have hpos : 0 ≤ p * q * (u true * v false - u false * v true) ^ 2 :=
        mul_nonneg (mul_nonneg (by dsimp [p]; norm_num) (by dsimp [q]; norm_num)) (sq_nonneg _)
      linarith
    have hjensen : (E μ (fun i => v i ^ 2)) ^ 3 ≤ E μ (fun i => v i ^ 6) := by
      have hsub : E μ (fun i => v i ^ 6) - (E μ (fun i => v i ^ 2)) ^ 3 =
          p * q * (v true ^ 2 - v false ^ 2) ^ 2 * ((1 + p) * v true ^ 2 + (2 - p) * v false ^ 2) := by
        simp [E, μ, p, q]; ring
      have hpos : 0 ≤ p * q * (v true ^ 2 - v false ^ 2) ^ 2 *
          ((1 + p) * v true ^ 2 + (2 - p) * v false ^ 2) := by
        refine mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [p]; norm_num) (by dsimp [q]; norm_num)) (sq_nonneg _)) ?_
        nlinarith [sq_nonneg (v true), sq_nonneg (v false),
          show (0 : ℝ) ≤ 1 + p by dsimp [p]; norm_num,
          show (0 : ℝ) ≤ 2 - p by dsimp [p]; norm_num]
      linarith
    have hm6 : (|m| ^ 3) ^ 2 ≤ (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6) := by
      have hm_eq : (|m| ^ 3) ^ 2 = (m ^ 2) ^ 3 := by
        calc
          (|m| ^ 3) ^ 2 = (|m| ^ 2) ^ 3 := by ring
          _ = (m ^ 2) ^ 3 := by rw [sq_abs]
      rw [hm_eq]
      have h1 : (m ^ 2) ^ 3 ≤ (E μ (fun i => u i ^ 2) * E μ (fun i => v i ^ 2)) ^ 3 :=
        pow_le_pow_left₀ (sq_nonneg m) hcs 3
      have hu3 : 0 ≤ (E μ (fun i => u i ^ 2)) ^ 3 :=
        pow_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hμ.pos i)) (sq_nonneg _))) 3
      have h2 : (E μ (fun i => u i ^ 2)) ^ 3 * (E μ (fun i => v i ^ 2)) ^ 3 ≤
          (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6) :=
        mul_le_mul_of_nonneg_left hjensen hu3
      nlinarith
    have hcoeff : (10 : ℝ) ^ 6 * ((1 / 100 : ℝ) ^ 3 * E μ (fun b => |g b| ^ 3)) ^ 2 ≤ 1 := by
      nlinarith
    have hstep :
        (10 : ℝ) ^ 6 * ((1 / 100 : ℝ) ^ 3 * |m| ^ 3 * E μ (fun b => |g b| ^ 3)) ^ 2 =
          ((10 : ℝ) ^ 6 * ((1 / 100 : ℝ) ^ 3 * E μ (fun b => |g b| ^ 3)) ^ 2) * (|m| ^ 3) ^ 2 := by
      ring
    rw [hstep]
    have hm6_0 : 0 ≤ (|m| ^ 3) ^ 2 := sq_nonneg _
    nlinarith
  · have hnn : ∀ b, 0 ≤ T (fun j => f j ^ 2) b := fun b =>
      mul_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hμ.pos i)) (sq_nonneg _))) (hfac_pos b)
    have hnoabs : E μ (fun b => |T (fun j => f j ^ 2) b| ^ 3) =
        E μ (fun b => (T (fun j => f j ^ 2) b) ^ 3) := by
      congr 1; funext b; rw [abs_of_nonneg (hnn b)]
    rw [hnoabs]
    have hgt1 : 1 < E μ (fun b => (T (fun j => f j ^ 2) b) ^ 3) := by
      simp [T, E, μ, f, g, p, q]
      norm_num
    linarith

#print axioms ce_drop_nonconstant
#print axioms ce_drop_pos_mass
#print axioms ce_drop_prod_bound
#print axioms ce_drop_f_nonneg
#print axioms ce_drop_preserves_mean
#print axioms ce_drop_map_one

end CubicParityNegControls
"""
    msg = call_ok(*lean_warn_err, "--stdin", stdin=counterexamples)
    for cname in (
        "ce_drop_nonconstant",
        "ce_drop_pos_mass",
        "ce_drop_prod_bound",
        "ce_drop_f_nonneg",
        "ce_drop_preserves_mean",
        "ce_drop_map_one",
    ):
        assert f"'CubicParityNegControls.{cname}' depends on axioms:" in msg, f"Missing axiom line for {cname}"
    print("[Gate 7d] Negative control D (6 formal Lean hypothesis-necessity counterexamples) PASS.", flush=True)


def main(build: Path) -> None:
    t0 = time.time()
    toolchain = (PROJ / "lean-toolchain").read_text().strip()
    assert toolchain == "leanprover/lean4:v4.37.0", toolchain

    prefix = Path(call_ok("lean", "--print-prefix", check_axioms=False).strip())
    pkgs = PROJ / ".lake" / "packages"
    libs = sorted(p for p in pkgs.glob("*/.lake/build/lib/lean") if p.is_dir())
    assert pkgs / "mathlib/.lake/build/lib/lean" in libs

    # Ensure project build output is excluded and no stale Mm dirs exist on LEAN_PATH
    for d in libs:
        assert not (d / "Mm").exists(), f"Stale Mm dir found in {d}"
    ENV["LEAN_PATH"] = os.pathsep.join(map(str, [build, *libs, prefix / "lib/lean"]))

    lean_bin = str(prefix / "bin" / "lean")
    lean_base = [
        lean_bin,
        "-j1",
        "-DElab.async=false",
        "-DrelaxedAutoImplicit=false",
        "-DmaxSynthPendingDepth=3",
    ]
    lean_warn_err = [*lean_base, "-DwarningAsError=true"]
    version = call_ok(lean_bin, "--version", check_axioms=False).strip()
    assert "version 4.37.0" in version, version
    print(f"[Gate 1] Toolchain: {toolchain} | {version}", flush=True)
    print(f"[Gate 1] README.md sha256: {hashlib.sha256(WRITEUP.read_bytes()).hexdigest()}", flush=True)

    # Gate 2 & 3: forbidden-token scan + fresh source-only compilation + Mathlib standard linters
    for name in MODS:
        src_path = PROJ / (name.replace(".", "/") + ".lean")
        out_path = build / (name.replace(".", "/") + ".olean")
        out_path.parent.mkdir(parents=True, exist_ok=True)
        source = src_path.read_text()
        sha = hashlib.sha256(source.encode()).hexdigest()
        scan_forbidden(name, source)
        t_mod = time.time()
        flags = list(lean_warn_err)
        if name == "Mm.CubicParity.Challenge":
            flags.append("-Dweak.linter.mathlibStandardSet=true")
        else:
            flags.extend(["-Dweak.linter.mathlibStandardSet=true", "-Dlinter.hashCommand=false"])
        msg = call_ok(*flags, "-R", str(PROJ), "-o", str(out_path), str(src_path))
        print(f"[Gate 2-3] build {name} sha256={sha} ({time.time() - t_mod:.2f}s)", flush=True)
        if msg.strip():
            print(msg.strip(), flush=True)

    # Gate 4: independent axiom check
    test_axiom_parser()
    ax_script = "import Mm.CubicParity.Main\n" + "".join(f"#print axioms {k}\n" for k in KEYS)
    ax_msg = call_ok(*lean_base, "--stdin", stdin=ax_script)
    for k in KEYS:
        m = re.search("'" + re.escape(k) + r"' depends on axioms: \[([^\]]*)\]", ax_msg)
        assert m is not None and axset(m.group(1)) <= STD, (k, ax_msg)
    print("[Gate 4b] Independent axiom inspection PASS:", flush=True)
    print(ax_msg.strip(), flush=True)

    # Gate 5: independent kernel replay with leanchecker & leanchecker-paranoid
    for mode in ("leanchecker", "leanchecker-paranoid"):
        checker = prefix / "bin" / mode
        assert checker.exists(), f"Missing {checker}"
        for name in MODS:
            t_chk = time.time()
            msg = call_ok(str(checker), "-v", name, check_axioms=False)
            assert re.findall(r"replaying ([\w.]+)", msg) == [name], (mode, name, msg[:700])
            print(f"[Gate 5] {mode} {name} PASS ({time.time() - t_chk:.2f}s)", flush=True)

    # Gate 6: statement fidelity and mutations
    check_statement_mutations(lean_warn_err)

    # Gate 7: negative controls (sorry, custom axiom, false target, 6 dropped-hypothesis counterexamples)
    run_negative_controls(lean_base, lean_warn_err, libs, prefix)

    print(
        f"PASS: {len(MODS)} modules compiled from source (1 CPU, warningAsError), "
        f"replayed by leanchecker + leanchecker-paranoid, 10 statement mutations rejected, "
        f"and all negative controls (sorry, axiom, false target, 6 hypothesis-necessity counterexamples) passed "
        f"in {time.time() - t0:.2f}s.",
        flush=True,
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmpdir:
        main(Path(tmpdir))
