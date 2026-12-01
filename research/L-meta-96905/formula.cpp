#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <unordered_map>
using namespace std;
constexpr int P=14,N=11,full=(1<<(P+N))-1,pos=(1<<P)-1,neg=full^pos;
constexpr uint64_t table=0xfeeaece0eee8e880ULL;
vector<unsigned char> exact(full+1,255),cost;
vector<vector<int>> layer;
vector<int> raw, rows;
unordered_map<unsigned long long,bool> memo;
int cap;
bool test(int problem,int leaves,string *w=nullptr);
string small(int problem,int s){
 for(int f:layer[s]){
  if(((f^neg)&problem)!=problem)continue;
  if(s==1){for(int i=0;i<(int)raw.size();i++)if(raw[i]==f)return to_string(i);}
  for(int i=1;i<=s/2;i++)for(int a:layer[i])for(int b:layer[s-i]){
   char op=(a|b)==f?'|':(a&b)==f?'&':0;
   if(op){
    // Reconstruct two concrete truth vectors by exact equality.
    auto recover=[&](auto&& self,int v,int k)->string{
     if(k==1){for(int i=0;i<(int)raw.size();i++)if(raw[i]==v)return to_string(i);abort();}
     for(int j=1;j<=k/2;j++)for(int x:layer[j])for(int y:layer[k-j]){
      char c=(x|y)==v?'|':(x&y)==v?'&':0;
      if(c)return "("+self(self,x,j)+c+self(self,y,k-j)+")";
     }abort();};
    return "("+recover(recover,a,i)+op+recover(recover,b,s-i)+")";
   }
  }
 }
 abort();
}
bool test(int problem,int leaves,string *w){
 if(cost[problem]<=leaves){if(w)*w=small(problem,cost[problem]);return true;}
 if(leaves<=cap || leaves<2)return false;
 auto key=((uint64_t)problem<<8)|leaves;
 if(!w && memo.count(key))return memo[key];
 for(int split:{neg,pos}){
  int side=problem&split, other=problem^side;
  for(int part=(side-1)&side;part;part=(part-1)&side){
   int a=other|part,b=other|(side^part),c=cost[a];
   if(c>leaves/2 || !test(b,leaves-c))continue;
   if(w){string v;test(b,leaves-c,&v);*w="("+small(a,c)+(split==neg?'&':'|')+v+")";}
   return memo[key]=true;
  }
 }
 return memo[key]=false;
}
int main(int argc,char**argv){
 cap=argc>1?atoi(argv[1]):11; layer.resize(cap+1);
 for(int desired:{1,0})for(int r=0;r<64;r++){
  auto bit=[](int i){return (int)(table>>i&1);};
  if(bit(r)!=desired)continue;
  bool boundary=true;
  for(int j=0;j<6;j++)if(((r>>j)&1)==desired && bit(r^(1<<j))==desired)boundary=false;
  if(boundary)rows.push_back(r);
 }
 if(rows.size()!=P+N)abort();
 for(int j=0;j<6;j++){int t=0;for(int i=0;i<P+N;i++)t|=((rows[i]>>j)&1)<<i;raw.push_back(t);exact[t]=1;layer[1].push_back(t);}
 for(int g=2;g+2<argc && string(argv[2])!="prices";g+=3){
  int a=atoi(argv[g]),b=atoi(argv[g+1]);
  int t=argv[g+2][0]=='a'?(raw[a]&raw[b]):(raw[a]|raw[b]);
  raw.push_back(t);
  if(exact[t]==255){exact[t]=1;layer[1].push_back(t);}
 }
 for(int s=2;s<=cap;s++){
  auto add=[&](int v){if(exact[v]==255){exact[v]=s;layer[s].push_back(v);}};
  for(int j=1;j<=s/2;j++)
   for(int a:layer[j])for(int b:layer[s-j]){add(a&b);add(a|b);}
  fprintf(stderr,"leaves %d: %zu\n",s,layer[s].size());fflush(stderr);
 }
 cost.assign(full+1,255);
 for(int f=0;f<=full;f++)cost[f^neg]=exact[f];
 for(int bit=1;bit<=full;bit*=2)for(int a=0;a<=full;a+=bit*2)for(int j=0;j<bit;j++)cost[a+j]=min(cost[a+j],cost[a+bit+j]);
 if(argc>=3 && string(argv[2])=="prices"){
  vector<uint64_t> ff={0,1};
  for(int i=0;i<5;i++){
   vector<uint64_t> ns;
   for(auto a:ff)for(auto b:ff)if(!(a&~b))ns.push_back(a|(b<<(1<<i)));
   ff.swap(ns);
  }
  if(ff.size()!=7581)abort();
  vector<unsigned char> answer(full+1,255);
  unsigned hist[32]={}, signatures[32]={}; uint64_t exemplar[32]={};
  for(auto a:ff)for(auto b:ff)if(!(a&~b)){
   uint64_t t=a|(b<<32);int sig=0;
   for(int j=0;j<P+N;j++)if(((t>>rows[j])&1)==(j>=P))sig|=1<<j;
   int price=answer[sig];
   if(price==255){
    if(!(sig&pos)||!(sig&neg))price=0;
    else{
     int s=cost[sig];if(s==255){s=cap+1;while(s<=2*cap+1&&!test(sig,s))s++;if(s>2*cap+1)abort();}
     price=s-1;
    }
    signatures[price]++;answer[sig]=price;
   }
   if(!hist[price])exemplar[price]=t;
   ++hist[price];
  }
  for(int i=0;i<32;i++)if(hist[i])printf("%d %u %u %016llx\n",i,hist[i],signatures[i],(unsigned long long)exemplar[i]);
  return 0;
 }
 for(int s=1;s<=2*cap+1;s++){string w;bool yes=test(full,s,&w);
  printf("%d %s %s\n",s,yes?"YES":"NO",w.c_str());fflush(stdout);if(yes)break;}
}
