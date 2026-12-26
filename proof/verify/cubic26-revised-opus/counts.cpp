// Exact counts of the two hand-treated configurations over F_q, q=3,5,7.
// oct: K_{2,2,2}, adjacent rank distance 2, opposite 3 (claim O(q^18)).
// bip: pentagonal bipyramid, adjacent distance 2, poles split by distance (claim O(q^21)).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <array>
#include <bitset>
using namespace std; typedef array<int,6> S; typedef unsigned long long u64;
int q; int md(int x){x%=q;return x<0?x+q:x;}
int det(const S&m){int a=m[0],b=m[1],c=m[2],d=m[3],e=m[4],f=m[5];return md(a*(d*f-e*e)-b*(b*f-e*c)+c*(b*e-d*c));}
int rk(const S&m){int a=m[0],b=m[1],c=m[2],d=m[3],e=m[4],f=m[5];if(det(m))return 3;
 if(md(a*d-b*b)||md(a*f-c*c)||md(d*f-e*e)||md(a*e-b*c)||md(b*f-c*e)||md(b*e-c*d))return 2;
 for(int x:m)if(x)return 1;return 0;}
bool sq(int x){for(int i=1;i<q;i++)if(i*i%q==x)return 1;return 0;}
// class of nondegenerate part: some nonzero principal minor of size r exists for symmetric rank r
int cls(const S&m){int r=rk(m);if(!r)return 0;int v=0;if(r==3)v=det(m);
 if(r==2){v=md(m[0]*m[3]-m[1]*m[1]);if(!v)v=md(m[0]*m[5]-m[2]*m[2]);if(!v)v=md(m[3]*m[5]-m[4]*m[4]);}
 if(r==1){v=m[0]?m[0]:m[3]?m[3]:m[5];} if(!v)abort(); return 2*r+(sq(v)?0:1);}
S sub(const S&a,const S&b){S c;for(int i=0;i<6;i++)c[i]=md(a[i]-b[i]);return c;}
int main(int c,char**v){q=atoi(v[1]);vector<S> G;long n=1;for(int i=0;i<6;i++)n*=q;
 map<int,pair<long,S>> orb;vector<S> R2;
 for(long t=0;t<n;t++){S m;long u=t;for(int i=0;i<6;i++){m[i]=u%q;u/=q;}G.push_back(m);auto&o=orb[cls(m)];o.first++;o.second=m;if(rk(m)==2)R2.push_back(m);}
 double oct=0,bip[4]={0,0,0,0};
 for(auto&[k,o]:orb){S Q=o.second;int r=rk(Q);vector<S> M;for(auto&x:R2)if(rk(sub(x,Q))==2)M.push_back(x);
  int N=M.size(),w=(N+63)/64;auto row=[&](const S&x,int d){vector<u64>b(w,0);for(int j=0;j<N;j++)if(rk(sub(x,M[j]))==d)b[j/64]|=1ull<<(j%64);return b;};
  if(r==0){ // closed 5-walks through one representative of each congruence class in R2
   map<int,pair<long,S>> s;for(auto&x:M){auto&y=s[cls(x)];y.first++;y.second=x;}
   for(auto&[kk,y]:s){auto a=row(y.second,2);vector<double> p(N),p2(N,0),p3(N,0);
    for(int j=0;j<N;j++)p[j]=(a[j/64]>>(j%64))&1;
    vector<int> nz;for(int j=0;j<N;j++)if(p[j])nz.push_back(j);
    for(int i=0;i<N;i++){double A=0;for(int j:nz)if(rk(sub(M[i],M[j]))==2)A++;p2[i]=A;}
    for(int i:nz)for(int j=0;j<N;j++)if(p2[j]&&rk(sub(M[i],M[j]))==2)p3[i]+=p2[j]; // p3 at nbrs of start = walks of length 3
    // walks of length 5 from start back = sum over i~start of (length-4 walks ending at i); use p2.A.p2
    double tot=0;for(int i=0;i<N;i++)if(p2[i]){double z=0;for(int j=0;j<N;j++)if(p2[j]&&rk(sub(M[i],M[j]))==2)z+=p2[j];tot+=z*p2[i];}
    bip[0]+=tot*y.first;}
   continue;}
  vector<vector<u64>> A2(N),A3(N);for(int i=0;i<N;i++){A2[i]=row(M[i],2);A3[i]=row(M[i],3);}
  vector<vector<int>> P(N,vector<int>(N));for(int i=0;i<N;i++)for(int j=0;j<=i;j++){int z=0;for(int t=0;t<w;t++)z+=__builtin_popcountll(A2[i][t]&A2[j][t]);P[i][j]=P[j][i]=z;}
  double tr=0;vector<double> h(N);for(int i=0;i<N;i++){fill(h.begin(),h.end(),0.);for(int j=0;j<N;j++)if(A2[i][j/64]>>(j%64)&1)for(int t=0;t<N;t++)h[t]+=P[j][t];for(int t=0;t<N;t++)tr+=h[t]*P[i][t];}
  bip[r]+=tr*o.first;
  if(r==3){double s=0;vector<u64>C(w);for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(A3[i][j/64]>>(j%64)&1){for(int t=0;t<w;t++)C[t]=A2[i][t]&A2[j][t];
    for(int t=0;t<w;t++)for(u64 b=C[t];b;b&=b-1){int x=t*64+__builtin_ctzll(b);for(int y=0;y<w;y++)s+=__builtin_popcountll(C[y]&A3[x][y]);}}
   oct+=2*s*o.first;}
 }
 printf("q=%d oct/q^18=%.5f",q,oct/pow(q,18));for(int r=0;r<4;r++)printf("  bip[%d]/q^21=%.5f",r,bip[r]/pow(q,21));puts("");
}
