// Exhaustive test of the combinatorial core of the cancellation lemma (all even signed parts B, relaxed A).
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std; typedef unsigned u;
int S[21][2]={{0,1},{0,4},{0,5},{0,6},{1,2},{1,3},{1,4},{1,5},{2,3},{2,4},{2,6},{3,5},{3,6},{4,6},{5,6},{0,1},{0,4},{2,3},{2,4},{3,5},{5,6}};
bool smallset(u A){ // classes after joining endpoints of steps outside A
  int p[7];iota(p,p+7,0);function<int(int)> f=[&](int x){return p[x]==x?x:f(p[x]);};
  for(int e=0;e<21;e++)if(!(A>>e&1))p[f(S[e][0])]=f(S[e][1]);
  int c[7]={},n=0,t=0;for(int i=0;i<7;i++)c[f(i)]++;for(int i=0;i<7;i++){n+=c[i]>0;t+=c[i]==2;}
  return n<=4||(n==5&&t==2);}
int main(){
  bool adj[7][7]={};for(auto&s:S)adj[s[0]][s[1]]=adj[s[1]][s[0]]=1;
  u inc[7]={};for(int e=0;e<21;e++)for(int k:{0,1})inc[S[e][k]]|=1u<<e;
  int ord[7]={1,0,4,2,3,5,6};int L[7];long all=0,nosmall=0,tests=0,bad=0,bigstate=0,okfull=0;long hist[8]={};
  function<void(int)> go=[&](int t){
    if(t<7){int v=ord[t];for(int m=0;m<128;m++){if(__builtin_popcount(m)&1||(!t&&m))continue;bool ok=1;
      for(int j=0;j<t&&ok;j++)if(adj[v][ord[j]]&&__builtin_popcount(m^L[ord[j]])>2)ok=0;
      if(ok){L[v]=m;go(t+1);}}return;}
    all++;u col[21],B=0;int act=0;for(int e=0;e<21;e++){col[e]=L[S[e][0]]^L[S[e][1]];if(col[e])B|=1u<<e;act|=col[e];}
    if(!B)return;
    // colour components
    bool sm=0;int left=act;while(left){int c=left&-left,o=0;while(o!=c){o=c;for(int e=0;e<21;e++)if(col[e]&c)c|=col[e];}if(__builtin_popcount(c)<=3)sm=1;left&=~c;}
    if(sm)return;nosmall++;vector<int> a;for(int i=0;i<7;i++)if(act>>i&1)a.push_back(i);hist[a.size()]++;
    int n=a.size(),N=1;for(int i=0;i<n;i++)N*=3;
    for(int f=0;f<21;f++)if(!(B>>f&1))for(int s=0;s<N;s++){tests++;
      int lab[7]={},big=0,x=s;for(int i=0;i<n;i++,x/=3){if(x%3==2)big|=1<<a[i];else for(int v=0;v<7;v++)if((L[v]>>a[i]&1)==x%3)lab[v]|=1<<a[i];}
      if(lab[S[f][0]]|lab[S[f][1]])continue;bool ok=1;int req[21];
      for(int e=0;e<21&&ok;e++){req[e]=lab[S[e][0]]|lab[S[e][1]];if(__builtin_popcount(req[e])>2)ok=0;if(col[e]&&(req[e]&~col[e]))ok=0;}
      if(!ok)continue;if(big)bigstate++;
      for(int l=0;l<7&&ok;l++)if(big>>l&1){u A=0;for(int e=0;e<21;e++)if(e!=f&&(col[e]?(col[e]>>l&1):__builtin_popcount(req[e])<=1))A|=1u<<e;if(smallset(A))ok=0;}
      if(ok){bad++;if(bad<5){printf("BAD f=%d big=%d labels",f,big);for(int v=0;v<7;v++)printf(" %d",L[v]);puts("");}}}
  };go(0);
  printf("even signed labelings %ld; no small component %ld; by active colours",all,nosmall);for(int i=0;i<8;i++)printf(" %ld",hist[i]);
  printf("\nstate tests %ld; survived small-colour constraints with a declared-large colour %ld; lemma violations %ld\n",tests,bigstate,bad);
}
