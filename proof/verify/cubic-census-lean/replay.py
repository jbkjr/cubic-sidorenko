"""Source-only kernel replay for the finite-profile theorem. Run with Python 3.11+."""
import hashlib,os,re,sys,subprocess as sp,tempfile,time
from pathlib import Path
if not __debug__:
    raise RuntimeError("enable assertions")
HERE=Path(__file__).resolve().parent
PROJECT=HERE.parents[1]/"lean/mm"
SOURCES=PROJECT/"Mm/CubicCensus"
MODS="Challenge Geometry Kernel CertData0 CertData1 CertData2 CertData3 MapData Catalog Partitions Bound Main Exceptions Result".split()
CLAIMS="geometry_section1 row_part_counts connRGS_length bell7_set_partitions checkCert_sound cubic_census_bound obstruction exceptional_sharpness classification need_exception".split()
ALLOWED={'propext','Classical.choice','Quot.sound'}
BLOCKED=re.compile(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|opaque|extern|run_cmd|elab|macro|syntax|notation|partial|set_option|ofReduceBool|trustCompiler|skipKernelTC)\b')
def source_scan(src):
    if m:=BLOCKED.search(src):raise ValueError(m.group())
    for m in re.finditer(r'(?m)^\s*(?:import +(\S+)|#(\w+))',src):
        imp,cmd=m.groups()
        if imp:assert imp.startswith(('Mathlib.','Mm.CubicCensus.')),imp
        if cmd:assert cmd=='print' and src[m.end():].startswith(' axioms '),cmd
def axiom_scan(msg,claims):
    for name in claims:
        m=re.search("'CubicCensus\\."+name+r"' depends on axioms: \[([^\]]*)\]",msg)
        assert m is not None,(name,msg[:500])
        deps=set(m[1].split(', '))
        assert deps<=ALLOWED,(name,deps)
def test(build):
    start=time.monotonic()
    assert (PROJECT/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0'
    prefix=Path(sp.check_output(['lean','--print-prefix'],cwd=PROJECT,text=True).strip())
    packages=PROJECT/'.lake/packages'
    libs=sorted(p for p in packages.glob('*/.lake/build/lib/lean') if p.is_dir())
    assert packages/'mathlib/.lake/build/lib/lean' in libs
    assert all(not (d/'Mm').exists() for d in libs)
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,[build,*libs,prefix/'lib/lean'])))
    def run(args,text=None,fails=None):
        r=sp.run(args,input=text,cwd=PROJECT,env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=750)
        if fails:
            assert r.returncode==1 and any(p in r.stdout for p in fails),r.stdout[:1250]
        elif r.returncode:
            raise RuntimeError(r.stdout[:3500]+r.stdout[3500:][-450:])
        return r.stdout
    v=run([prefix/'bin/lean','--version'])
    assert 'version 4.37.0' in v
    print(v.strip())
    lean=[prefix/'bin/lean','-j1','-DElab.async=false','-DrelaxedAutoImplicit=false',
          '-DmaxSynthPendingDepth=3','-DmaxHeartbeats=1400000']
    warn=lean+['-Dweak.linter.mathlibStandardSet=true','-DwarningAsError=true']
    out=build/'Mm/CubicCensus'
    out.mkdir(parents=True)
    for m in MODS:
        t=time.monotonic()
        src=SOURCES/(m+'.lean')
        source_scan(src.read_text())
        flags=warn+(['-Dlinter.hashCommand=false'] if m in ('Main','Exceptions','Result') else [])
        r=run([*flags,'-R',PROJECT,'-o',out/(m+'.olean'),src])
        print('built',m,hashlib.sha256(src.read_bytes()).hexdigest(),round(time.monotonic()-t,1))
        if m=='Main':axiom_scan(r,"obstruction cubic_census_bound geometry_section1 bell7_set_partitions row_part_counts".split())
    audit="import Mm.CubicCensus.Result\n"+''.join('#print axioms CubicCensus.'+x+'\n' for x in CLAIMS)
    ax=run(lean+['--stdin'],audit)
    axiom_scan(ax,CLAIMS)
    print(ax.strip())
    controls(lean,run,ax)
    for mode in ['leanchecker','leanchecker-paranoid']:
        for m in MODS:
            t=time.monotonic()
            name='Mm.CubicCensus.'+m
            r=run([prefix/'bin'/mode,'-v',name])
            assert re.findall(r'replaying ([\w.]+)',r)==[name],r[:300]
            print('replayed',mode,m,round(time.monotonic()-t,1))
    print('PASS all checks',len(MODS),'modules',round(time.monotonic()-start,1),'s')
def controls(lean,run,ax):
    for s in ('axiom broken : False','theorem broken : False := by sorry','example : True := by native_decide'):
        try:source_scan(s)
        except ValueError:continue
        raise AssertionError(s)
    try:axiom_scan(ax.replace('Quot.sound','sorryAx'),CLAIMS)
    except AssertionError:pass
    else:raise AssertionError('failed axiom mutation')
    print('rejected forbidden syntax and unexpected axiom')
    s=(SOURCES/'Main.lean').read_text().split('#print')[0]
    for a,b in [(' = 38 ∧',' = 37 ∧'),('{3,5}]','{3,6}]'),(').card = 4 ∧',').card = 5 ∧'),
                ('hi : n ≤ 6','hi : n ≤ 7'),('2 * orderCost','3 * orderCost')]:
        assert s.count(a)==1,a
        run(lean+['--stdin'],s.replace(a,b),['Type mismatch','Application type mismatch'])
        print('rejected theorem change',a,'->',b)
    # Actual checker accepts a tiny certificate from the first data shard.
    small="""import Mm.CubicCensus.Kernel
open CubicCensus Cert
example : checkCanonProb ⟨2, 6, 0, true, false⟩ (W 8 7) = true := by decide
"""
    run(lean+['--stdin'],small)
    for fault in [small.replace('W 8 7','W 0 7'),small.replace('2, 6,','2, 5,')]:
        run(lean+['--stdin'],fault,['is false','failed for proposition'])
    print("checked a real certificate, rejected a repeated vertex and a weight at equality")
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(tmp))
