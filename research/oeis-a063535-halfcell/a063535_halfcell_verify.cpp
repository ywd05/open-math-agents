// A063535: verify via at most two prime witnesses per Oppermann half-cell.
// Build: g++ -std=c++17 -O3 -fopenmp a063535_halfcell_verify.cpp -o verify
// Run: OMP_NUM_THREADS=4 ./verify 1000000
// Optional second argument: first n to check (default 5).
// Tests all prime triples whose middle prime b < (N+1)^2.
// Primality: deterministic 64-bit Miller-Rabin bases (Jim Sinclair, 2011),
// https://miller-rabin.appspot.com/. This is not a Lean certificate.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using u64 = std::uint64_t;
using u128 = unsigned __int128;
using i128 = __int128;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128(a)*b)%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;while(e){if(e&1)r=mulmod(r,a,m);e>>=1;if(e)a=mulmod(a,a,m);}return r;}
static bool prime(u64 n){
  if(n<2)return false;
  for(u64 p:{2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL})if(n%p==0)return n==p;
  u64 d=n-1;unsigned s=0;while((d&1)==0){d>>=1;++s;}
  for(u64 a:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){
    a%=n;if(a==0)continue;
    u64 x=powmod(a,d,n);if(x==1||x==n-1)continue;
    bool pass=false;for(unsigned r=1;r<s;++r){x=mulmod(x,x,n);if(x==n-1){pass=true;break;}}
    if(!pass)return false;
  }return true;
}
// Smallest prime strictly between lo and hi, or 0 if none.
static u64 witness(u64 lo,u64 hi){if(lo<2&&2<hi)return 2;u64 x=lo+1;if(!(x&1))++x;for(;x<hi;x+=2)if(prime(x))return x;return 0;}
static u64 next_prime(u64 b){u64 x=b+1;if(x<=2)return 2;if(!(x&1))++x;while(!prime(x))x+=2;return x;}
static u64 prev_prime(u64 b){u64 x=b-1;if(x<=2)return 2;if(!(x&1))--x;while(x>2&&!prime(x))x-=2;return x<2?2:x;}
static bool good(u64 a,u64 b,u64 c){i128 D=i128(c)-2*i128(b)+i128(a);return ((u128(b)*b<u128(a)*c)==(D>0));}
int main(int argc,char**argv){
  u64 N=argc>1?std::stoull(argv[1]):1000000;
  u64 start_n=argc>2?std::stoull(argv[2]):5;
  if(start_n<5||start_n>N||N>100000000ULL)throw std::invalid_argument("require 5 <= start_n <= N <= 100000000");
  u64 failures=0,small=0,empty=0,single=0,rich=0,last_single=0,max1=0,max2=0;
  auto start=std::chrono::steady_clock::now();
  if(start_n==5)for(u64 b=3;b<25;++b)if(prime(b)){++small;if(!good(prev_prime(b),b,next_prime(b)))++failures;}
  #pragma omp parallel for schedule(static) reduction(+:failures,empty,single,rich) reduction(max:last_single,max1,max2)
  for(u64 n=start_n;n<=N;++n){
    std::array<u64,3> edges={n*n,n*(n+1),(n+1)*(n+1)};
    for(unsigned j=0;j<2;++j){
      u64 L=edges[j],U=edges[j+1],p=witness(L,U);
      if(!p){++empty;continue;}max1=std::max(max1,p-L);
      u64 q=witness(p,U);if(q){++rich;max2=std::max(max2,q-L);continue;}
      ++single;last_single=std::max(last_single,n);if(!good(prev_prime(p),p,next_prime(p)))++failures;
    }
  }
  std::cout<<"start_n="<<start_n<<" N="<<N<<" middle_prime_strict_upper_bound="<<(N+1)*(N+1)<<"\n"
    <<"small_middle_primes_checked="<<small<<"\n"
    <<"empty_cells="<<empty<<" singleton_cells="<<single<<" cells_with_two_witnesses="<<rich<<"\n"
    <<"total_cells="<<empty+single+rich<<" expected_cells="<<2*(N-start_n+1)<<"\n"
    <<"last_singleton_cell_n="<<last_single<<"\n"
    <<"largest_first_witness_offset="<<max1<<" largest_second_witness_offset="<<max2<<"\n"
    <<"counterexamples="<<failures<<"\n"
    <<"elapsed_seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
  return failures || (empty+single+rich!=2*(N-start_n+1));
}
