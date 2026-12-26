// Independent check of the section-5 scores: enumerate ALL endomorphisms of H (built from
// the triangle list) and evaluate the printed and the corrected score, lexicographically by round.
#include <cstdio>
#include <vector>
#include <array>
#include <algorithm>
#include <string>
#include <set>
#include <map>
using namespace std; typedef vector<int> VI;
int main(){
 const char*T[10]={"236","123","014","124","246","015","135","356","056","046"};
 string dbl[6]={"01","04","23","24","35","56"};
 vector<VI> nb(16); vector<array<int,2>> E;
 auto add=[&](int a,int b){nb[a].push_back(b);nb[b].push_back(a);E.push_back({a,b});};
 for(int i=0;i<10;i++)for(int j=i+1;j<10;j++){string s;for(char c:string(T[i]))if(string(T[j]).find(c)!=string::npos)s+=c;
  if(s.size()!=2)continue; int k=-1;for(int t=0;t<6;t++)if(dbl[t]==s)k=t; if(k<0)add(i,j);else{add(i,10+k);add(j,10+k);}}
 printf("steps %zu\n",E.size());
 // refinement rounds
 VI col(16,0); vector<vector<VI>> N; vector<VI> Cs;
 while(1){int c=*max_element(col.begin(),col.end())+1; vector<VI> n(16,VI(c)); for(int v=0;v<16;v++)for(int u:nb[v])n[v][col[u]]++;
  map<pair<int,VI>,int> id; for(int v=0;v<16;v++)id[{col[v],n[v]}]=0; int k=0;for(auto&p:id)p.second=k++;
  N.push_back(n);Cs.push_back(col); if(k==c)break; for(int v=0;v<16;v++)col[v]=id[{col[v],n[v]}];}
 int r=N.size(); printf("rounds %d; final classes:",r);
 for(int c=0;c<16;c++){string s;for(int v=0;v<16;v++)if(col[v]==c)s+=" "+to_string(v);if(s.size())printf(" [%s ]",s.c_str());}puts("");
 // scores: D doubled when dm=2
 auto score=[&](const VI&f,int dm){VI q(r);for(int t=0;t<r;t++){int x=0;for(int v=0;v<16;v++)for(int a:N[t][f[v]])x-=a*a;
   for(auto&e:E){int a=f[e[0]],b=f[e[1]];x+=dm*(N[t][b][Cs[t][a]]+N[t][a][Cs[t][b]]);}q[t]=x;}return q;};
 VI ord={0},par={-1};set<int>in={0};for(size_t i=0;i<ord.size();i++)for(int u:nb[ord[i]])if(!in.count(u)){in.insert(u);ord.push_back(u);}
 VI f(16,-1),best1,best2,arg1,arg2,idm(16);for(int i=0;i<16;i++)idm[i]=i; long cnt=0,n1=0,n2=0; vector<VI> arr2;
 auto rec=[&](auto&&self,int i)->void{ if(i==16){cnt++;VI a=score(f,1),b=score(f,2);
   if(best1.empty()||a>best1){best1=a;n1=0;arg1=f;} if(a==best1)n1++;
   if(best2.empty()||b>best2){best2=b;n2=0;arr2.clear();} if(b==best2){n2++;arr2.push_back(f);} return;}
  int v=ord[i];int w=-1;for(int u:nb[v])if(f[u]>=0){w=u;break;}
  VI cand;if(w<0)for(int x=0;x<16;x++)cand.push_back(x);else cand=nb[f[w]];
  for(int x:cand){bool ok=1;for(int u:nb[v])if(f[u]>=0&&!count(nb[x].begin(),nb[x].end(),f[u]))ok=0;
   if(ok){f[v]=x;self(self,i+1);f[v]=-1;}}};
 rec(rec,0);
 auto pr=[&](const char*s,const VI&x){printf("%s",s);for(int a:x)printf(" %d",a);puts("");};
 printf("endomorphisms %ld\n",cnt);
 pr("FACTOR-1  identity score by round:",score(idm,1)); pr("FACTOR-1  best endomorphism score:",best1);printf("  number %ld\n",n1);pr("  a maximizer:",arg1);
 pr("FACTOR-2 identity score by round:",score(idm,2)); pr("FACTOR-2 best endomorphism score:",best2);printf("  number %ld\n",n2);for(auto&a:arr2)pr("  maximizer:",a);
}
