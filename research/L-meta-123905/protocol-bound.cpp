// Exact Karchmer-Wigderson protocol search using a signed rectangle weight.
// A protocol node splits either its positive rows or its negative columns.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using Mask=unsigned;
int np,nn,cap;
std::vector<int> pos,neg;
std::vector<int16_t> weights;
std::unordered_map<uint64_t,bool> cache;
long long visited=0;
int bound(Mask p,Mask n){
 int weight=weights[(size_t(p)<<nn)|n];
 return std::max(1,(weight+cap-1)/cap);
}
bool leaf(Mask p,Mask n){
 for(int v=0;v<10;v++){
  bool ok=true;
  for(int i=0;i<np;i++)if((p>>i)&1)ok&=v==pos[i]/5 || v==5+pos[i]%5;
  for(int i=0;i<nn;i++)if((n>>i)&1)ok&=v!=neg[i]/5 && v!=5+neg[i]%5;
  if(ok)return true;
 }
 return false;
}
bool fits(Mask p,Mask n,int budget){
 if(bound(p,n)>budget)return false;
 uint64_t key=((uint64_t(p)<<nn)|n)*32+budget;
 auto stored=cache.find(key);if(stored!=cache.end())return stored->second;
 ++visited;
 bool possible=leaf(p,n);
 for(int side=0;!possible && side<2;side++){
  Mask base=side?n:p;
  for(Mask a=(base-1)&base;a && !possible;a=(a-1)&base){
   Mask b=base^a;if(a>b)continue;
   Mask p1=side?p:a,n1=side?a:n,p2=side?p:b,n2=side?b:n;
   int lo=bound(p1,n1),hi=budget-bound(p2,n2);
   for(int k=lo;k<=hi && !possible;k++)
    possible=fits(p1,n1,k) && fits(p2,n2,budget-k);
  }
 }
 return cache.emplace(key,possible).first->second;
}
int main(){
 std::cin>>np>>nn>>cap;if(np+nn!=25 || np!=14 || cap!=12)return 2;
 pos.resize(np);neg.resize(nn);for(auto& x:pos)std::cin>>x;for(auto& x:neg)std::cin>>x;
 Mask P=1u<<np,N=1u<<nn;weights.resize(size_t(P)*N);
 for(int i=0;i<np;i++)for(int j=0;j<nn;j++){
  int x;std::cin>>x;weights[(size_t(1u<<i)<<nn)|(1u<<j)]=x;
 }
 for(int i=0;i<np;i++)for(Mask n=1;n<N;n++)if(n&(n-1)){
  size_t s=size_t(1u<<i)<<nn;weights[s|n]=weights[s|(n&(n-1))]+weights[s|(n&-n)];
 }
 for(Mask p=1;p<P;p++)if(p&(p-1))for(Mask n=1;n<N;n++)
  weights[(size_t(p)<<nn)|n]=weights[(size_t(p&(p-1))<<nn)|n]+weights[(size_t(p&-p)<<nn)|n];
 // Check every possible labeled leaf before using signed weights to prune.
 for(int v=0;v<10;v++){
  Mask a=0,b=0;
  for(int i=0;i<np;i++)if(v==pos[i]/5 || v==5+pos[i]%5)a|=1u<<i;
  for(int j=0;j<nn;j++)if(v!=neg[j]/5 && v!=5+neg[j]%5)b|=1u<<j;
  for(Mask p=a;p;p=(p-1)&a)for(Mask n=b;n;n=(n-1)&b)if(bound(p,n)>1)return 3;
 }
 for(int budget:{14,15}){
  bool feasible=fits(P-1,N-1,budget);
  std::cout<<"leaves "<<budget<<" feasible "<<feasible<<" visited "<<visited<<std::endl;
 }
}
