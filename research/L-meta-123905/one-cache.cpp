// Smaller-operand formula enumeration on a 5 x 5 one-hot promise.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using Mask=uint32_t;
constexpr Mask full=(1<<25)-1, goal=16133349;
struct Gate { char op; int a,b; };
struct Formulas {
 std::vector<Mask> raw;
 std::vector<uint8_t> price=std::vector<uint8_t>(1u<<25,255);
 std::vector<std::vector<Mask>> exact;
 std::unordered_map<uint64_t,int> failed;
 std::vector<Gate> witness;
 Formulas(std::vector<Mask> signals,int max):raw(signals),exact(max+1){
  for(Mask x:raw){price[x]=0;exact[0].push_back(x);}
  for(int k=1;k<=max;k++){
   auto add=[&](Mask x){ if(price[x]==255){price[x]=k;exact[k].push_back(x);} };
   for(int j=0;2*j<k;j++)
    for(Mask a:exact[j])for(Mask b:exact[k-1-j]){add(a&b);add(a|b);}
  }
 }
 // Emit a formula of minimum known cost for a fully specified smaller side.
 int emit(Mask x){
  int k=price[x];
  if(!k)return std::find(raw.begin(),raw.end(),x)-raw.begin();
  for(int i=0;2*i<k;i++)for(Mask a:exact[i])for(Mask b:exact[k-1-i]){
   char op=(a&b)==x?'a':(a|b)==x?'o':0;
   if(op){int l=emit(a),r=emit(b);witness.push_back({op,l,r});return raw.size()+witness.size()-1;}
  }
  std::abort();
 }
 // p and n are required true/false promise cells. The larger side has unconstrained size.
 int cover(Mask p,Mask n,int k){
  for(int j=0;j<(int)raw.size();j++)if(!(p&~raw[j])&&!(n&raw[j]))return j;
  if(!k)return -1;
  uint64_t key=(uint64_t(p)<<25)|n;
  auto it=failed.find(key);if(it!=failed.end()&&it->second>=k)return -1;
  for(int s=0;2*s<k;s++)for(Mask a:exact[s]){
   char op=0;int b=-1;
   if(!(a&n)&&(p&a)){b=cover(p&~a,n,k-1-s);op='o';}
   if(b<0 && !(p&~a)&&(n&~a)){b=cover(p,n&a,k-1-s);op='a';}
   if(b>=0){int l=emit(a);witness.push_back({op,l,b});return raw.size()+witness.size()-1;}
  }
  // Negative memo entries are only an accelerator; eviction does not remove cases.
  if(failed.size()>750000)failed.clear();
  failed[key]=k;return -1;
 }
};
int main(){
 std::vector<Mask> raw(10);
 for(int x=0;x<25;x++){raw[x/5]|=1u<<x;raw[5+x%5]|=1u<<x;}
 int tested=0;std::array<int,15> hist{};
 for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)for(char op:{'a','o'}){
  Mask z=op=='a'?raw[i]&raw[j]:raw[i]|raw[j];
  if(!z||z==full||std::find(raw.begin(),raw.end(),z)!=raw.end())continue;
  auto sig=raw;sig.push_back(z);Formulas f(sig,6);++tested;
  for(int k=11;k<=14;k++){
   int o=f.cover(goal,full^goal,k);
   if(o<0)continue;
   if((int)f.witness.size()!=k)return 3;
   auto vals=sig;
   for(auto [ac,a,b]:f.witness){if(a>=(int)vals.size()||b>=(int)vals.size())return 4;vals.push_back(ac=='a'?vals[a]&vals[b]:vals[a]|vals[b]);}
   if(vals.at(o)!=goal)return 5;
   ++hist[k];
   std::cout<<i<<" "<<j<<" "<<op<<" "<<k<<" "<<o;
   for(auto [ac,a,b]:f.witness)std::cout<<" "<<ac<<" "<<a<<" "<<b;
   std::cout<<std::endl;break;
  }
 }
 std::cerr<<"tested "<<tested;
 for(int k=11;k<=14;k++)std::cerr<<" cost"<<k<<"="<<hist[k];
 std::cerr<<std::endl;
}
