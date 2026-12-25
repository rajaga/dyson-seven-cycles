"""Independent boundary and exact template verifier. Python standard library only."""
import json
from collections import Counter
from pathlib import Path
from itertools import product
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

O = (0,0,0)
X,Y,Z = (1,0,0),(0,1,0),(0,0,1)
def add(*v):
    return tuple(map(sum,zip(*v)))
def neg(v):
    return tuple(-i for i in v)
A,B,C = (3,1,0),(1,0,3),(0,3,1)
m = [(0,0,2),(0,1,1),(0,2,0),(1,0,1),(1,1,0),(2,2,2),(2,0,0)]
def theta(a):
    d,i=divmod(a,7)
    return (0 if i==0 else 1-2*(d%2)), (O,X,Y,Z,Z,Y,X)[i]
def g(a):
    return a*(7-a)//2

def templates():
    marks, terms = [], []
    for k,I in enumerate(((0,1,2,3),(0,1,2,3),(0,1,2,5))):
        h=11+k-sum(I)
        assert h%7
        row=[0]*3
        extra=Counter()
        for b in I:
            slots=[a for a in I if a!=b]+[h+b]
            assert sum(slots)==11+k
            if b==0:
                for a in slots:
                    assert 1<=a<=6
                    row[min(a,7-a)-1]+=1 if a<=3 else -1
                continue
            eta=(k-3)*b-2*b*b
            assert sum(g(a)-g(a-b) for a in slots)==-eta
            j=(5-eta)%7
            sign=-1
            v=add(X,Y,Z,m[j])
            for a in slots:
                d,t=theta(a-b)
                assert d
                v=add(v,neg(t))
                sign*=d
                if a:
                    d,t=theta(a)
                    v=add(v,t)
                    sign*=d
            if sign:
                assert v in (A,B,C)
                extra[j,v]+=sign
        marks.append(row)
        terms.append(extra)
    assert marks==[[1,0,1],[0,1,1],[1,-1,0]]
    assert terms==[Counter({(3,B):1,(4,A):-1}),Counter({(3,B):1,(1,C):-1}),Counter({(1,C):1,(4,A):-1})]
    units=[add(X,Y),add(X,Z),neg(add(Y,Z)),add(Y,Z),neg(add(X,Z)),neg(add(X,Y))]
    e=[(0,1,add(Y,neg(X))),(1,-1,add(Z,neg(Y))),(2,-1,O),(5,1,add(X,neg(Z)))]
    for r,ds in enumerate([(3,-1,0),(2,1,-1),(2,0,1)],1):
        pool=[Counter(),Counter()]
        def emit(c,j,*slots):
            for w in product(*[(A,B) if a==C else (a,) for a in slots]):
                pool[c<0][j,w.count(A),w.count(B)]+=abs(c)
        d=[sum(x*y for x,y in zip(col,ds)) for col in zip(*marks)]
        i=2 if r==2 else 1
        assert d==[(3,0,-1)[a]+(0,-1,3)[a] if i==1 else (1,3,0)[a]+(0,-1,3)[a] for a in range(3)]
        for b in (i,3):
            s,t=theta(3*b)
            assert 3*g(2*b)==3*g(b)+g(3*b)
            target=add((3,3,3),*[theta(2*b)[1]]*3,*[neg(theta(b)[1])]*3,neg(t))
            x=(C,B,A)[b-1]
            assert target==add(x,x)
            emit(-s,5,x,x)
        extra=Counter()
        for n,row in zip(ds,terms):
            for label,c in row.items():
                extra[label]+=n*c
        for (j,v),c in extra.items():
            emit(c,j,v)
        multipliers=([(1,-1,O),(3,1,C),(4,-1,O),(5,-1,B)] if r==2 else
                     [(2,-1,O),(4,-1,O),(5,-1,B),(6,1,A)])
        for q,c,w in multipliers:
            for shift,s,t in e:
                j=(q-shift)%7
                v=add(t,m[j],units[q-1])
                assert v in (A,B,C,O)
                emit(-s*c,j,w,v)
        assert pool[0]==pool[1]
        print('rank',r,'opposite template pairs',sum(pool[0].values()))

def partitions(n,m):
    if not n:
        yield ()
    for i in range(1,min(n,m)+1):
        for p in partitions(n-i,i):
            yield (i,)+p
def star(p):
    return tuple(sum(a>=i for a in p) for i in range(1,p[0]+1))
def rank(p):
    return p[0]-len(p)

def verify(path):
    data=json.loads(Path(path).read_text())
    n=data['N']
    P=set(partitions(n,n))
    assert n%7==5 and len(P)==data['partitions']
    assert len(data['paths'])==len(data['cycles'])
    seen=set()
    for row,paths in zip(data['cycles'],data['paths']):
        row=list(map(tuple,row))
        assert [rank(p)%7 for p in row]==list(range(7))
        assert row[4:]==list(map(star,row[1:4][::-1]))
        assert not seen.intersection(row)
        seen.update(row)
        assert len(paths)==3
        for r,path in enumerate(paths,1):
            assert path and len(path)%2==0
            assert len({json.dumps(x) for x in path})==len(path)
            def decode(point):
                i,x=point
                assert i in range(5)
                if i==2:
                    assert tuple(x) in P
                    return i,tuple(x),0,1
                l,p=x
                p=tuple(p)
                assert p in P and type(l) is int
                a=7*l+[0,0,0,r-1,r][i]
                assert (rank(p)<=a)==(a<0)
                sign=(1 if a<0 else -1)*(-1 if i==4 else 1)
                if i==1:
                    return i,star(p),-7*l,sign
                return i,p,a+(i==3),sign
            D=list(map(decode,path))
            assert D[0][1:]==(row[0],rank(row[0]),1)
            assert D[-1][1:]==(row[r],rank(row[r]),-1)
            for h,(left,right) in enumerate(zip(D,D[1:])):
                i,p,j,s=left
                u,q,b,t=right
                assert s==-t
                if h%2:
                    assert (q,b)==(p,j) and rank(p)!=j
                    assert {i,u}==({2,0 if rank(p)>0 else 1} if j==0 else {0,1} if j%7==0 else {3,4})
                elif r==3 and 4 in (i,u):
                    assert i==u==4 and star(p)==q and j+b==-1
    assert seen==P
    print('N',n,'partitions',len(P),'cycles',len(data['cycles']),'PASS')

if __name__=='__main__':
    templates()
    for path in sys.argv[1:] or sorted(Path(__file__).parent.glob('cycles-*.json')):
        verify(path)
