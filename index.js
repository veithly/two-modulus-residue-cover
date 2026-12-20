"use strict";

/* Exact two-modulus covering. The two phase families must have different
   moduli; equal moduli can simply be merged into a single local budget. */

function nat(x, label, minimum = 0n) {
  const y = typeof x === "bigint" ? x : Number.isSafeInteger(x) ? BigInt(x) : -1n;
  if (y < minimum) throw new RangeError(label + " must be an exact integer >= " + minimum);
  return y;
}
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function min(a,b) { return a<b?a:b; }
function lim(q,d) { return min(q,d); }

function model(a,b,qa,qb,opts={}) {
  if(!opts||typeof opts!=="object"||Array.isArray(opts))throw new TypeError("options must be an object");
  a=nat(a,"a",1n); b=nat(b,"b",1n);
  qa=nat(qa,"quota for a"); qb=nat(qb,"quota for b");
  if(a===b) throw new RangeError("combine equal moduli into one phase family");
  const mode=opts.mode??"atMost", distinct=opts.distinct??true;
  if(!["atMost","exact"].includes(mode)||typeof distinct!=="boolean")throw new RangeError("invalid mode or distinct flag");
  if(mode==="exact"&&distinct&&(qa>a||qb>b))throw new RangeError("requested exact distinct quota exceeds the number of phases");
  const g=gcd(a,b), A=a/g, B=b/g, k=lim(qa,a), h=lim(qb,b);
  const M=g*A*B;
  return {a,b,qa,qb,k,h,g,A,B,M,mode,distinct};
}

/** Closed formula, with a compact witness (opposite gcd-class directions). */
function uniformMaximum(a,b,qa,qb,opts={}) {
  const m=model(a,b,qa,qb,opts);
  const {g,A,B,k,h,M}=m, u=k/A,r=k%A,v=h/B,s=h%B,t=u+v;
  const intersectionInLeastPeriod=t+1n<g?0n:t+1n===g?r*s:(t-g)*A*B+r*B+s*A;
  const coveredInLeastPeriod=k*B+h*A-intersectionInLeastPeriod;
  const period=nat(opts.period??M,"period",1n);
  if(period%M)throw new RangeError("period must be a multiple of the lcm");
  const factor=period/M;
  return {...m,period,coveredInLeastPeriod,intersectionInLeastPeriod,covered:coveredInLeastPeriod*factor,
    compact:[{modulus:m.a,fullGcdClasses:u,partial:r,direction:"low-to-high"},
      {modulus:m.b,fullGcdClasses:v,partial:s,direction:"high-to-low"}]};
}

/** Expand the compact witness to actual [modulus,residue] choices when small. */
function actualUniformPhases(solved,maxOutput=100000n){
  if(!solved||typeof solved!=="object")throw new TypeError("a uniform result is required");
  // Revalidate numeric inputs; do not trust forged witness metadata.
  const {a,b,qa,qb,k,h,g,A,B,mode,distinct}=model(solved.a,solved.b,solved.qa,solved.qb,{mode:solved.mode,distinct:solved.distinct});
  const total=mode==="exact"?qa+qb:k+h;
  if(total>nat(maxOutput,"maxOutput",1n)||total>=4294967296n)throw new RangeError("expanded witness exceeds maxOutput or the array size limit");
  const phases=[];
  function put(d,requested,count,width,rev){
    let left=count,i=0n;
    while(left){
      const label=rev?g-1n-i:i, take=min(left,width);
      for(let j=0n;j<take;j++)phases.push([d,label+g*j]);
      left-=take;i++;
    }
    if(mode==="exact"){
      for(let j=count;j<requested;j++){
        if(distinct)throw Error("internal exact distinct phase count invariant");
        phases.push([d,0n]);
      }
    }
  }
  put(a,qa,k,A,false);put(b,qb,h,B,true);
  return phases;
}

function chooseCountBounded(n,k,limit){
  k=Math.min(k,n-k);let out=1n;
  for(let i=1;i<=k;i++){
    out=out*BigInt(n-k+i)/BigInt(i);
    if(out>limit)return limit+1n;
  }
  return out;
}
function eachSubset(n,k,visit){
  const p=Array.from({length:k},(_,i)=>i);
  while(true){
    visit(p);
    let j=k-1;while(j>=0&&p[j]===n-k+j)j--;
    if(j<0)return;
    p[j]++;for(let i=j+1;i<k;i++)p[i]=p[i-1]+1;
  }
}
/** Exact weighted oracle/solver. Index weights by residues in one lcm period.
    Enumerate subsets on the cheaper side; solve the other side by top marginals. */
function weightedMaximum(a,b,qa,qb,weights,opts={}){
  const m=model(a,b,qa,qb,opts);
  if(!Array.isArray(weights)||BigInt(weights.length)!==m.M)throw new RangeError("weights must have one entry per least-period residue");
  const maxLeaves=nat(opts.maxLeaves??200000n,"maxLeaves",1n);
  if(m.M>maxLeaves)throw new RangeError("leaf count exceeds maxLeaves");
  const total=m.mode==="exact"?m.qa+m.qb:m.k+m.h;
  if(total>nat(opts.maxOutput??200000n,"maxOutput",1n)||total>=4294967296n)throw new RangeError("witness exceeds maxOutput or the array size limit");
  const nA=Number(m.a),nB=Number(m.b),qA=Number(m.k),qB=Number(m.h);
  const countLimit=nat(opts.maxEnumerations??100000n,"maxEnumerations",1n);
  const cA=chooseCountBounded(nA,qA,countLimit),cB=chooseCountBounded(nB,qB,countLimit),flip=cB<cA;
  const count=flip?cB:cA;
  if(count>countLimit)throw new RangeError("exact weighted subset count exceeds maxEnumerations");
  const rows=flip?nB:nA,cols=flip?nA:nB,qr=flip?qB:qA,qc=flip?qA:qB;
  const perSubset=m.M+BigInt(cols)*(BigInt(Math.ceil(Math.log2(cols)))+2n);
  if(count*perSubset>nat(opts.maxWork??40000000n,"maxWork",1n))throw new RangeError("estimated exact weighted work exceeds maxWork");
  const cell=Array.from({length:rows},()=>[]),rowSum=Array(rows).fill(0n),colSum=Array(cols).fill(0n);
  for(let x=0;x<weights.length;x++){
    const r=x%rows,c=x%cols,w=nat(weights[x],"leaf weight");
    if(w){cell[r].push([c,w]);rowSum[r]+=w;colSum[c]+=w;}
  }
  let best=-1n,winRows=[],winCols=[],examined=0n;
  eachSubset(rows,qr,R=>{
    const marg=colSum.slice();let score=0n;
    for(const r of R){score+=rowSum[r];for(const [c,w] of cell[r])marg[c]-=w;}
    const C=Array.from({length:cols},(_,i)=>i).sort((i,j)=>marg[i]>marg[j]?-1:marg[i]<marg[j]?1:i-j).slice(0,qc);
    for(const c of C)score+=marg[c];
    if(score>best){best=score;winRows=R.slice();winCols=C;}
    examined++;
  });
  const phases=[];
  function add(d,asked,rs){
    for(const r of rs)phases.push([d,BigInt(r)]);
    if(m.mode==="exact")for(let i=BigInt(rs.length);i<asked;i++)phases.push([d,0n]);
  }
  add(m.a,m.qa,flip?winCols:winRows);add(m.b,m.qb,flip?winRows:winCols);
  return {covered:best,phases,examined,enumeratedModulus:flip?m.b:m.a};
}


module.exports = {maxUniformCoverage: uniformMaximum, expandUniformWitness: actualUniformPhases, maxWeightedCoverage: weightedMaximum};
