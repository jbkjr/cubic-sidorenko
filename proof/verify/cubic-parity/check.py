"""Replays exact integer checks with adverse inputs. No numerical optimizers."""
import subprocess,sys,tempfile
from pathlib import Path
import count as c
if not __debug__:raise RuntimeError('assertions disabled')
here=Path(__file__).resolve().parent

def must_reject(label,operation):
    try:operation()
    except AssertionError:print('caught',label)
    else:raise RuntimeError('failed to detect '+label)

def check_scores():
    # The C++ program enumerates every endomorphism. Its FACTOR-1 column
    # refers to the initial draft (edge coefficient 1), and FACTOR-2 to 2.
    with tempfile.TemporaryDirectory() as t:
        binname=Path(t)/'scores'
        subprocess.run(['c++','-std=c++17','-O2',str(here/'scores.cpp'),'-o',str(binname)],check=True)
        s=subprocess.check_output([str(binname)],text=True)
    print(s,end='')
    assert 'endomorphisms 986876\n' in s
    wrong,right=s.split('FACTOR-2 identity score by round:')
    assert '  number 1024\n' in wrong and '  number 2\n' in right
    assert 'FACTOR-2 best endomorphism score: 114 74 62 54 50 46 42' in right
    assert '  maximizer: 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15\n' in right
    assert '  maximizer: 3 4 7 0 1 8 9 2 5 6 15 14 13 12 11 10\n' in right
    # Independent algebra check on an explicit fold using the geometric edge list.
    P,N,tau=c.geometry()
    fold=[2 if v in {0,1,2,5,9,13,14,15} else 10 for v in range(16)]
    assert all(fold[v] in N[fold[u]] for u,v in P)
    def test(factor,f):
        degree=list(map(len,N))
        value=sum(factor*(degree[f[u]]+degree[f[v]]) for u,v in P)-sum(degree[j]**2 for j in f)
        expected=sum(d*d-(d-degree[j])**2 for d,j in zip(degree,f))
        assert value==expected
    test(2,fold)
    must_reject('missing factor two',lambda:test(1,fold))

def check_counts():
    c.geometry()
    c.check_all()
    first=c.M[-1]
    c.M[-1]=(0,6)
    must_reject('moved double edge',c.geometry)
    c.M[-1]=first
    gen=c.allpart
    c.allpart=lambda V:iter(())
    must_reject('empty census',c.check_all)
    c.allpart=gen
    orig=c.dim
    c.dim=lambda K:orig(K)+1
    must_reject('increase insertion cost',c.check_all)
    c.dim=orig
    real=c.profiles
    c.profiles=lambda p,m:((k,w,v) for k,w,v in real(p,m) if len(p)!=6)
    must_reject('omit all six-block cases',c.check_all)
    c.profiles=real
    print('PASS geometry and ranks, including four mutations')

if __name__=='__main__':
    check_counts()
    check_scores()
    print('PASS full finite replay and five controls')
