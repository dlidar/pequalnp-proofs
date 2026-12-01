#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <vector>
#include <unordered_map>
using namespace std;
using U=unsigned; using L=unsigned long long;
constexpr U M=16133349, mask=(1u<<25)-1;
struct Edges{array<L,3> pos{},dif{};};
unordered_map<U,Edges> table;
Edges edge(U a){
 auto it=table.find(a);if(it!=table.end())return it->second;
 Edges e;int h=0;
 for(int i=0;i<25;i++)if(M>>i&1)for(int j=0;j<25;j++)if(!(M>>j&1)){
 int x=a>>i&1,y=a>>j&1; L b=1ull<<(h%64);if(x>y)e.pos[h/64]|=b;if(x!=y)e.dif[h/64]|=b;h++;}
 if(table.size()<200000)table.emplace(a,e);return e;
}
using Cover=array<L,3>; Cover all; struct G{int op;U a,b,z;}; vector<G> path; long long nodes;
bool dfs(int k,int t,vector<U> const&w){
 ++nodes; if(find(w.begin(),w.end(),M)!=w.end())return true;
 int n=w.size(),extra=k+1-n-t;if(!k||extra<0)return false;
 vector<Cover> es(n);Cover sum{};for(int i=0;i<n;i++){auto e=edge(w[i]);es[i]=t?e.dif:e.pos;for(int j=0;j<3;j++)sum[j]|=es[i][j];}if(sum!=all)return false;
 for(int i=0;i<n;i++)for(int j=i;j<n;j++){
 U a=w[i],b=w[j];vector<U> r;Cover c{};for(int z=0;z<n;z++)if(z!=i&&z!=j){r.push_back(w[z]);for(int h=0;h<3;h++)c[h]|=es[z][h];}
 for(int op=(i==j?2:0);op<=(i==j?2:1);op++){
 if(op==2&&!t)continue;U z=op==0?a&b:op==1?a|b:mask^a;
 if(!z||z==mask||find(w.begin(),w.end(),z)!=w.end())continue;
 Cover v=t?edge(z).dif:edge(z).pos;
 for(unsigned keep=0;keep<(i==j?2u:4u);keep++){
 if(popcount(keep)>extra)continue;bool good=true;
 for(int h=0;h<3;h++)if((c[h]|v[h]|(keep&1?es[i][h]:0)|(keep&2?es[j][h]:0))!=all[h]){good=false;break;}
 if(!good)continue;auto ch=r;ch.push_back(z);if(keep&1)ch.push_back(a);if(keep&2)ch.push_back(b);
 path.push_back({op,a,b,z});if(dfs(k-1,t-(op==2),ch))return true;path.pop_back();
 }}}
 return false;
}
int main(){setbuf(stdout,nullptr);all=edge(M).pos;vector<U>raw(10);for(int i=0;i<25;i++){raw[i/5]|=1u<<i;raw[5+i%5]|=1u<<i;}
 for(int k=7;k<=16;k++){nodes=0;for(int t=0;t<=k;t++)for(unsigned s=1;s<1024;s++){if(popcount(s)+t>k+1)continue;vector<U>w;for(int i=0;i<10;i++)if(s>>i&1)w.push_back(raw[i]);
 if(dfs(k,t,w)){printf("found %d nodes %lld\n",k,nodes);auto stock=raw;for(auto [op,a,b,z]:path){printf("%d %ld %ld\n",op,find(stock.begin(),stock.end(),a)-stock.begin(),find(stock.begin(),stock.end(),b)-stock.begin());stock.push_back(z);}return 0;}}
 printf("excluded %d nodes %lld\n",k,nodes);}}
