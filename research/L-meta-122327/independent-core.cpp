#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
U target;
vector<pair<int,int>> pairsToSeparate;
set<vector<U>> visited[12];
vector<U> solution;
U canon(U a){return min(a,~a);}
bool check(vector<U> wires,int k) {
 sort(wires.begin(),wires.end());int m=wires.size();
 if(binary_search(wires.begin(),wires.end(),canon(target)))return true;
 if(k==0||m>k+1||!visited[k].insert(wires).second)return false;
 for(auto [x,y]:pairsToSeparate){bool diff=false;for(U w:wires)if(((w>>x)^(w>>y))&1){diff=true;break;}if(!diff)return false;}
 for(int i=0;i<m;i++)for(int j=0;j<i;j++){
  U a=wires[i],b=wires[j];vector<U> base;
  for(int l=0;l<m;l++)if(l!=i&&l!=j)base.push_back(wires[l]);
  for(auto x:{a,~a})for(auto y:{b,~b}){
   U z=canon(x&y);if(z==0||binary_search(wires.begin(),wires.end(),z))continue;
   for(int mask=0;mask<4;mask++){auto v=base;v.push_back(z);if(mask&1)v.push_back(a);if(mask&2)v.push_back(b);if(v.size()<=size_t(k)&&check(v,k-1)){solution.push_back(z);return true;}}
  }
 }
 return false;
}
int main(int argc,char** argv){
 const int vars=6; target=0;vector<U> raw(vars,0);
 vector<pair<int,int>> edges;int a,b;ifstream e(argv[1]);while(e>>a>>b)edges.emplace_back(a,b);
 for(int x=0;x<(1<<vars);x++){
  for(int i=0;i<vars;i++)if(x&(1<<i))raw[i]|=U(1)<<x;
  for(auto [i,j]:edges)if((x>>i)&(x>>j)&1){target|=U(1)<<x;break;}
 }
 for(U &w:raw)w=canon(w);
 for(int gap=1;gap<=vars;gap++)for(int x=0;x<64;x++)for(int y=0;y<x;y++)
  if(__builtin_popcount(x^y)==gap&&(((target>>x)^(target>>y))&1))pairsToSeparate.push_back({x,y});
 cout<<"target "<<target<<" pairs "<<pairsToSeparate.size()<<endl;
 int k=stoi(argv[2]);bool yes=check(raw,k);cout<<(yes?"fits":"excluded")<<" "<<k<<" visited";for(int i=0;i<=k;i++)cout<<" "<<visited[i].size();cout<<endl;
}
