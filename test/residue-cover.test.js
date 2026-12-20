'use strict';

const test = require('node:test');
const assert = require('node:assert/strict');
const {maxUniformCoverage, expandUniformWitness, maxWeightedCoverage}=require('../index.js');

function literalWeight(weights, phases) {
  let score=0n;
  for(let x=0;x<weights.length;x++)if(phases.some(([d,r])=>BigInt(x)%d===r))score+=BigInt(weights[x]);
  return score;
}
function witnessCounts(phases, a, b, qa, qb, distinct=true) {
  const seen=new Set();let ca=0n,cb=0n;
  for(const [d,r] of phases){
    assert.ok((d===a||d===b)&&r>=0n&&r<d);
    if(d===a)ca++;else cb++;
    const k=d+":"+r;
    if(distinct)assert.ok(!seen.has(k));
    seen.add(k);
  }
  assert.equal(ca,qa);assert.equal(cb,qb);
}

// Independent literal oracle: all subsets of phases and their union masks.
function maskTables(m,L){
  const n=1<<m, table=Array(n).fill(0n), count=new Uint8Array(n), bucket=Array(m).fill(0n);
  for(let x=0;x<L;x++)bucket[x%m]|=1n<<BigInt(x);
  for(let x=1;x<n;x++){const low=x&-x,prev=x^low,r=31-Math.clz32(low);count[x]=count[prev]+1;table[x]=table[prev]|bucket[r];}
  return {table,count};
}
function pop(v){let t=0;while(v){t++;v&=v-1n;}return t;}
function uniformOracle(a,b,L){
  const X=maskTables(a,L),Y=maskTables(b,L),out=Array.from({length:a+1},()=>new Uint16Array(b+1));
  for(let i=0;i<X.table.length;i++)for(let j=0;j<Y.table.length;j++){
    const w=pop(X.table[i]|Y.table[j]), r=out[X.count[i]], c=Y.count[j];if(w>r[c])r[c]=w;
  }
  return out;
}
function weightedOracles(a,b,q,h,L){
  const X=maskTables(a,L),Y=maskTables(b,L),masks=new Set();
  for(let i=0;i<X.table.length;i++)if(X.count[i]===q)for(let j=0;j<Y.table.length;j++)if(Y.count[j]===h)masks.add(X.table[i]|Y.table[j]);
  return [...masks];
}
function literalBest(w, masks){
  let best=0n;
  for(const m of masks){
    let score=0n;for(let j=0;j<w.length;j++)if(m>>BigInt(j)&1n)score+=w[j];
    if(score>best)best=score;
  }
  return best;
}
function gcd(x,y){while(y)[x,y]=[y,x%y];return x;}

test('positive gcd, strict loss to the naive capped sum, actual witness',()=>{
  const u=maxUniformCoverage(4,6,3,2);
  assert.equal(u.covered,11n);assert.equal(u.intersectionInLeastPeriod,2n);assert.equal(u.g,2n);
  const witness=expandUniformWitness(u);
  witnessCounts(witness,4n,6n,3n,2n);
  assert.equal(literalWeight(Array(12).fill(1n),witness),u.covered);
  assert.equal(maxUniformCoverage(4,6,3,3,{period:120n}).covered,120n);
});

test('budget semantics: at most, exact-distinct, and exact-repeated',()=>{
  const a=maxUniformCoverage(2,3,4,5);
  witnessCounts(expandUniformWitness(a),2n,3n,2n,3n,true);
  const b=maxUniformCoverage(2,3,4,5,{mode:'exact',distinct:false,period:30n});
  witnessCounts(expandUniformWitness(b),2n,3n,4n,5n,false);
  assert.equal(b.covered,30n);
  assert.throws(()=>maxUniformCoverage(2,3,4,5,{mode:'exact'}),RangeError);
  assert.throws(()=>maxUniformCoverage(2,3,1,1,{period:14n}),RangeError);
  assert.throws(()=>maxUniformCoverage(3,3,1,2),RangeError);
  assert.throws(()=>maxUniformCoverage(2,3,1,1,{mode:null,distinct:"yes"}),RangeError);
});

test('compact solution handles huge inputs without iterating through their residues',()=>{
  const g=1n<<512n, a=2n*g, b=3n*g;
  const u=maxUniformCoverage(a,b,2n*g-1n,2n);
  assert.equal(u.covered,6n*g-1n);
  assert.equal(u.compact[0].fullGcdClasses,g-1n);
  assert.throws(()=>expandUniformWitness(u,100n),RangeError);
  const small=maxUniformCoverage(a,b,1n,1n);
  const p=expandUniformWitness(small,2n);
  assert.equal(small.covered,5n);
  witnessCounts(p,a,b,1n,1n,true);
  assert.ok(p[0][1] % g !== p[1][1] % g);
});

test('independent uniform brute force, every quota for distinct moduli through 8',()=>{
  for(let a=1;a<=8;a++)for(let b=1;b<=8;b++)if(a!==b){
    const L=a*b/gcd(a,b), result=uniformOracle(a,b,L), units=Array(L).fill(1n);
    for(let k=0;k<=a;k++)for(let h=0;h<=b;h++){
      const u=maxUniformCoverage(a,b,k,h), w=expandUniformWitness(u);
      assert.equal(u.covered, BigInt(result[k][h]));
      assert.equal(literalWeight(units,w),u.covered);
      witnessCounts(w,BigInt(a),BigInt(b),BigInt(k),BigInt(h));
    }
  }
});

test('weighted marginals are insufficient; BigInt masses remain exact',()=>{
  const x=1n<<545n, w1=Array(6).fill(2n*x), w2=[4n*x,2n*x,0n,0n,2n*x,4n*x];
  const a=maxWeightedCoverage(2,3,1,1,w1);
  const b=maxWeightedCoverage(2,3,1,1,w2);
  assert.equal(a.covered,8n*x);assert.equal(b.covered,10n*x);
  assert.equal(literalWeight(w1,a.phases),a.covered);
  assert.equal(literalWeight(w2,b.phases),b.covered);
});

test('exhaustive weighted oracle over ternary weights and all 2-by-3 quotas',()=>{
  const c=[];
  for(let i=0;i<=2;i++)for(let j=0;j<=3;j++)c.push([i,j,weightedOracles(2,3,i,j,6)]);
  for(let u=0;u<729;u++){
    let z=u;const w=[];for(let j=0;j<6;j++){w.push(BigInt(z%3));z=Math.floor(z/3);}
    for(const [i,j,masks] of c){
      const f=maxWeightedCoverage(2,3,i,j,w);
      assert.equal(f.covered,literalBest(w,masks));
      assert.equal(f.covered,literalWeight(w,f.phases));
      witnessCounts(f.phases,2n,3n,BigInt(i),BigInt(j));
    }
  }
});

test('seeded compatible and incompatible row-column tests with large weights',()=>{
  let state=0x7e1922a4;
  const rng=()=>state=(Math.imul(1664525,state)+1013904223)>>>0;
  for(let z=0;z<180;z++){
    const [a,b]=[[4,6],[6,9],[4,5],[2,7]][z%4],L=a*b/gcd(a,b),k=rng()%(a+1),h=rng()%(b+1);
    const w=Array.from({length:L},()=>BigInt(rng()>>>27)*(1n<<220n)+BigInt(rng()>>>27));
    const f=maxWeightedCoverage(a,b,k,h,w);
    assert.equal(f.covered,literalBest(w,weightedOracles(a,b,k,h,L)));
    assert.equal(f.covered,literalWeight(w,f.phases));
    witnessCounts(f.phases,BigInt(a),BigInt(b),BigInt(k),BigInt(h));
  }
});

test('weighted resource guards and exact witness padding',()=>{
  const w=[4n,2n,0n,0n,2n,4n];
  assert.throws(()=>maxWeightedCoverage(2,3,1,1,w,{maxEnumerations:1n}),RangeError);
  assert.throws(()=>maxWeightedCoverage(2,3,1,1,w,{maxWork:1n}),RangeError);
  assert.throws(()=>maxWeightedCoverage(2,3,1,1,w,{maxLeaves:5n}),RangeError);
  assert.throws(()=>maxWeightedCoverage(2,3,1,1,w,{maxOutput:1n}),RangeError);
  assert.throws(()=>maxWeightedCoverage(2,3,1,1,[4n,2n,0n]),RangeError);
  assert.throws(()=>maxWeightedCoverage(2,3,1,1,[4n,2n,0n,-1n,2n,4n]),RangeError);
  const f=maxWeightedCoverage(2,3,4,5,w,{mode:'exact',distinct:false});
  assert.equal(f.covered,12n);
  witnessCounts(f.phases,2n,3n,4n,5n,false);
  assert.equal(literalWeight(w,f.phases),12n);
});
