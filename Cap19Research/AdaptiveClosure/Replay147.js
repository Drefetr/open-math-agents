"use strict";
// Node 18+ or a JavaScript console. All priced quantities are BigInt.
// Full mode requires the archived prices and the imported floor source.
// Only --test uses the independently reconstructed comparison recurrence.
const I=BigInt, pos=x=>Math.max(0,x), div=(x,y)=>Math.floor(x/y);
const valid=(v,l,h)=>Number.isSafeInteger(v)&&l<=v&&v<=h;
const check=(c,label)=>{if(!c) throw Error(label)};
const negInf=-(1n<<160n);
function repair(C,z,b) {
  let d=z+b, top=0;
  for(let j=1;j<=C+1-d;j++) {
    let col=0, priv=0;
    for(let i=0;i<=j;i++){
      if(i) {priv+=i+1;priv-=priv*i%2}
      col=Math.max(col,Math.min(C-2+(j-i),2*(j-i)+priv));
    }
    top=Math.max(top,2*(C+2+(j>1?1:0))*(C+1-d-j)+2*j*b+z*col);
  }
  return top;
}
function engine(par,raw) {
  const {C,n,q,beta}=par, c=C-8;
  check(valid(C,9,40)&&valid(n,2,500)&&valid(q,2,n)&&valid(beta,8,200),"parameters");
  check(raw!==null&&typeof raw==="object"&&!Array.isArray(raw),"price record");
  const p={}, lev=new Set();
  for(const key of "u v inactive Z paid F G H root energy reserve".split(" ")) p[key]=0n;
  if(par.crossing) p.bare=0n;
  for(const [key,v] of Object.entries(raw)){
    if(!Object.hasOwn(p,key)){
      const hit=/^(cs|ts|c|t)(-?[1-9][0-9]*|0)$/.exec(key);
      check(hit&&valid(+hit[2],-200,200),"invalid price "+key);
      lev.add(+hit[2]);
    }
    check(valid(v,["u","v","inactive"].includes(key)?-10000000:0,10000000),"sign or size");
    p[key]=I(v);
  }
  const bare=p.bare??0n;
  check(bare<=2n*p.paid,"terminal anchor not monotone");
  const R=Array.from(lev).sort((a,b)=>a-b).map(r=>{
    let cs=p["cs"+r]||0n,ts=p["ts"+r]||0n;
    return {r,A:cs+(p["c"+r]||0n),T:ts+(p["t"+r]||0n),S:cs+ts};
  });
  const segment=(lo,hi,f)=>{for(let i=lo;i<=hi;i++)f(i)};
  const hMin=3-2*c,hMax=c;
  const clamp=(v,x)=>Math.min(x,pos(v));
  const U=(r,x,l)=>clamp(div(r-1+2*(c-l),3),x);
  function host(s,on,z,b,a,w) {
    const d=z+b,h=b-a,o=z-w,t=a+w,y=s-t;
    const D=repair(C,z,b), M=(C-d+3)*(C-d+2)*(C-d+1)/6-1;
    const J=2*(h+o)*a+o*w;
    const F=2*t*b+w*z-(z===0?pos(16*a-D):0)-(on?2*b+z+24+4*(n-1-d)-D:w);
    const G=J-(a===0?2*h:0)-(on?0:w+Math.max(4*y-D,-2*b));
    const H=J-(on?0:w+Math.max(4*y-D,0,2*(y-M)));
    return (p.paid+(on?0n:p.inactive))*I(z+2*b)+p.u*I(on?h:-a)+p.v*I(on?o:-w)
       +p.F*I(F)+p.G*I(G)+p.H*I(H)+(on?(p.root+p.energy)*I(w-8):0n);
  }
  // Results indexed by peak. Use the full marked-degree range
  // and bucket preterminal scores by (a,H) before the peak tests.
  function active(){
    const stay={},last={},bucket=Array.from({length:c+1},()=>({}));
    segment(hMin,hMax,m=>{stay[m]=last[m]=negInf});
    let groups=0,hostTests=0,labels=0;
    segment(0,c,x=>segment(0,c-x,b=>segment(0,b,a=>{
      const w=x+8,h=b-a;
      groups++;
      let base=negInf,pick=negInf;
      for(let z=w;z<=C-b;z++){
        let v=host(0,true,z,b,a,w),g=v-p.inactive*I(2*h+z-w);
        if(v>base)base=v;
        if(g>pick)pick=g;
        hostTests++;
      }
      const late=({r,A,T})=>A*I(U(r,x,h))+T*I(U(r,x,b));
      let floor=0n,i=R.length;
      for(let m=hMax;m>=hMin;m--){
        while(i&&R[i-1].r>m) floor+=late(R[--i]);
        let v=base+floor+(2*h<=m+2*c?p.reserve:0n);
        if(v>stay[m])stay[m]=v;
        let f=pick+floor-p.paid*I(16+4*h)-bare*I(a);
        if(2*h<=m+2*c&&f>last[m])last[m]=f;
      }
      segment(0,x,e=>segment(h,b,B=>{
        const H=3*e+2*B-2*c;
        if(H<hMin)return;
        labels++;
        let v=pick-p.paid*I(16+2*e+4*B)-p.energy*I(2*e)+bare*I(2*B-b-h);
        for(const j of R) v+=j.r<=H?8n*j.A+I(8+a)*j.T:late(j)-I(2*e)*j.S;
        if(v>(bucket[a][H]??negInf))bucket[a][H]=v;
      }));
    })));
    const pre={};
    segment(hMin,hMax,m=>{pre[m]=negInf});
    bucket.forEach((scores,a)=>{
      let best=negInf;
      for(let m=hMax;m>=hMin;m--){
        if((scores[m]??negInf)>best) best=scores[m];
        if(best===negInf)continue;
        let v=best;
        for(const j of R)if(j.r<=m)v-=8n*j.A+I(8+a)*j.T;
        if(v>pre[m])pre[m]=v;
      }
    });
    return {stay,last,pre,groups,hostTests,labels};
  }
  function term(k,child) {
    const N=n-1-k;
    let d0=negInf,d1=negInf;
    segment(0,C,d=>{
      const m=pos(N-d-1),f=child(m);
      check(valid(f,0,10000000),"missing child floor "+m);
      const v=p.Z*I(N*d-2*(d*d+f))-p.paid*I(d);
      if(v>d1)d1=v;
      const w=v-p.inactive*I(d);
      if(w>d0)d0=w;
    });
    return {d0,d1};
  }
  function target(s,k,m){
    check(valid(s,q,n)&&valid(k,0,s-q)&&valid(m,hMin,hMax),"grid");
    const gap=s-q-k,L=I(beta+8*k);
    const discount=I(c*div(gap,11)+pos(C-beta)*div(gap,q-1));
    let v=(3n*p.F+p.root+p.energy)*L-p.energy*discount+p.reserve*I(q-1);
    for(const j of R) if(j.r>m) v+=(j.A+j.T)*L-j.S*discount;
    return v;
  }
  return {active,term,target,host,hMin,hMax,R,p};
}
// A direction supplies six arrays and two multipliers per peak.
// Group coincident (z,b,a+w) before evaluating the inactive envelopes.
function tables(par,raw,child){
  const {C,n,q}=par,t=engine(par,raw),{p,R,host}=t;
  const {stay,pre,last}=t.active(), lines=[],off=Array(n+1).fill(negInf);
  const K={},J={};
  for(let m=t.hMin;m<=t.hMax;m++){
    K[m]=3n*p.F+p.root+p.energy;J[m]=p.energy;
    for(const j of R) if(j.r>m){K[m]+=j.A+j.T;J[m]+=j.S}
  }
  const degree = k => lines[k] ??= t.term(k,child);
  for(let z=0;z<=C;z++) if(z!==1) for(let b=0;b+z<=C;b++){
    const d=z+b,D=repair(C,z,b),M=(C-d+3)*(C-d+2)*(C-d+1)/6-1;
    const charge=x=>p.G*I(Math.max(4*x-D,-2*b))+p.H*I(Math.max(4*x-D,0,2*(x-M)));
    const base=Array(d+1).fill(negInf);
    for(let a=0;a<=b;a++)for(let w=0;w<=z;w++){
      const f=host(0,false,z,b,a,w)+charge(-a-w);
      if(f>base[a+w])base[a+w]=f;
    }
    for(let r=0;r<=d;r++){
      const ends=Array.from(new Set([q,n+1,...[Math.ceil((D-2*b)/4),Math.ceil(D/4),M,Math.ceil((D-2*M)/2)]
                  .map(j=>j+r).filter(s=>s>q&&s<=n)])).sort((a,b)=>a-b);
      for(let i=0;i+1<ends.length;i++){
        const l=ends[i],h=ends[i+1]-1;
        let val=base[r]-charge(l-r);
        const step=l===h?0n:base[r]-charge(l+1-r)-val;
        for(let s=l;s<=h;s++,val+=step) if(val>off[s])off[s]=val;
      }
    }
  }
  function gap(s,k,m){
    const g=s-k-q,{d0,d1}=degree(k);
    const loss=(C-8)*div(g,11)+pos(C-par.beta)*div(g,q-1);
    return I(par.beta+8*k)*K[m]-I(loss)*J[m]+p.reserve*I(q-1)
      -I(s-k-1)*(stay[m]+2n*d1)-I(k)*pre[m]-last[m]-I(n-s)*(off[s]+2n*d0);
  }
  return {stay,pre,last,off,degree,K,J,gap,t};
}
const par={C:19,n:147,q:20,beta:16};
const seed={"u":205668,"v":-22883,"inactive":-21374,"Z":763,"paid":100000,"F":1905,"G":4421,"H":159,"energy":35583,"reserve":245220,"cs-9":40471,"cs-7":36468,"cs-5":37688,"c-3":16043,"ts-3":15381,"cs-1":30426,"t-1":13434,"ts1":36364,"ts3":49551,"ts5":36482,"cs7":9813,"ts7":19115,"ts9":21576};
const child=m=>[1187,1163,1139,1116,1093,1069,1045,1023,1000,980,958,937,916,897,876,854,833,812,793,774,755,736][133-m];
const proposal={"u":205664,"v":-22892,"inactive":-21374,"Z":778,"paid":100000,"F":1905,"G":4441,"H":160,"energy":35626,"reserve":245220,"cs-9":40469,"cs-7":36466,"cs-5":37688,"c-3":16086,"ts-3":15381,"cs-1":30437,"t-1":13434,"ts1":36364,"ts3":49570,"ts5":36501,"cs7":9813,"ts7":19115,"ts9":21576};

function parseChild(src){
  const m=/\bdef\s+flo18\b[\s\S]*?\b0x([0-9A-Fa-f_]+)/.exec(src);
  check(m,"no flo18 hex numeral");
  const h=m[1].replaceAll("_","");
  check(h.length===402,"expected 134 packed floors");
  const f=j=>j>=134?100000:parseInt(h.slice(399-3*j,402-3*j),16);
  for(let j=112;j<=133;j++)check(f(j)===child(j),"floor drift at "+j);
  return f;
}
function quoteBid(t){
  const {p,R}=t;
  const tuple=x=>"⟨"+x.join(", ")+"⟩";
  const cuts=R.map(({r})=>tuple([r,...["c","t","cs","ts"].map(k=>p[k+r]??0n)]));
  return tuple([..."u v inactive Z paid F G H root energy reserve".split(" ").map(k=>p[k]),
    "["+cuts.join(", ")+"]"]);
}
function intro(modules,ns=""){
  return modules.map(name=>"import "+name+"\n").join("")+
    "\nnamespace Erdos151.PriceCheck.Replay"+ns+"\nopen Erdos151.Cap19\n"+
    "set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n";
}
function chain(P,lo,hi,at,indent="  "){
  // Each head theorem is opaque. Only the current index is reduced.
  const steps=[];
  for(let k=lo;k<=hi;k++)
    steps.push(indent+"refine closedNext (P := "+P+") (l := "+k+") (u := "+hi+") "+at(k)+" ?_");
  return steps.join("\n")+"\n"+indent+"intro i h₁ h₂\n"+indent+"omega\n";
}
const endNS="\nend Erdos151.PriceCheck.Replay\n";
function sheet(id,t,w){
  const word=x=>"0x"+x.toString(16);
  const mask=xs=>word([...xs].reduce((a,i)=>a|(1n<<I(i)),0n));
  const packed=(xs,f)=>word([...xs].reduce((a,i)=>{
    const x=f(i)+100000000000000n;
    check(x>=0n&&x<(1n<<48n),"lane overflow");
    return a|(x<<I(48*i));
  },0n));
  const peaks=[...w.m].map(m=>m+19);
  const entries=[quoteBid(t.t),mask(w.s),mask(peaks),mask(w.k),
    packed(w.s,s=>t.off[s]),...["stay","pre","last"].map(key=>packed(peaks,i=>t[key][i-19])),
    ...["d0","d1"].map(key=>packed(w.k,k=>t.degree(k)[key])),
    ...["K","J"].map(key=>packed(peaks,i=>t[key][i-19]))];
  return "def sheet"+id+" : Sheet :=\n  ⟨"+entries.join(",\n   ")+"⟩\n";
}

function direction(id){
  let code=intro(["PriceInputs","PriceValues"]);
  code+="theorem valid"+id+" : sheet"+id+".Valid inputs := by\n"+
    "  refine ⟨?_, ?_, ?_, ?_⟩\n"+
    "  · exact List.mem_of_getElem? (l := bids147) (i := "+(id-1)+") (by rfl)\n"+
    "  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n"+
    "#print axioms valid"+id+"\n";
  return code+endNS;
}

function emitValues(values){
  let code=intro(["PriceSheet"])+values.join("\n");
  // A balanced tree bounds the reduction depth. Each leaf is an original bid.
  function tree(l,h){
    if(l===h)return "sheet"+l;
    const mid=(l+h)>>1;
    return "(if j ≤ "+mid+" then "+tree(l,mid)+" else "+tree(mid+1,h)+")";
  }
  return code+"\ndef select : Selector := fun j => "+tree(1,61)+"\n"+endNS;
}

function emitSelector(dirs){
  let code=intro(dirs)+"theorem valid : ValidSelect select := by\n  intro j\n  unfold select\n";
  function proof(l,h,indent){
    if(l===h)return indent+"exact ⟨inputs,valid"+l+"⟩\n";
    const mid=(l+h)>>1;
    return indent+"split\n"+indent+"·\n"+proof(l,mid,indent+"  ")+indent+"·\n"+proof(mid+1,h,indent+"  ");
  }
  return code+proof(1,61,"  ")+"#print axioms valid\n"+endNS;
}

function emitSupport(s,words){
  check(words.length===s-19,"missing k row");
  let code=intro(["PriceValues"]);
  words.forEach((word,k)=>{
    code+="private theorem row"+s+"K"+k+" : ValidSelect select → GoodRow "+s+" "+k+" :=\n"+
      "  row_of_check select "+word+" "+s+" "+k+" (by decide) (by decide) (by decide +kernel)\n";
  });
  code+="theorem support"+s+" : ∀ k, 0 ≤ k → k ≤ "+(s-20)+" → ValidSelect select → GoodRow "+s+" k := by\n";
  code+=chain("(fun k => ValidSelect select → GoodRow "+s+" k)",0,s-20,k=>"row"+s+"K"+k);
  return code+"#print axioms support"+s+"\n"+endNS;
}

function emitPins(f) {
  const bs=Array.from({length:61},(_,i)=>"sheet"+(i+1)+".bid");
  const floors=Array.from({length:146},(_,i)=>f(i));
  return "theorem originalDirections : bids147 = ["+bs.join(",")+"] := by rfl\n"+
    "theorem originalFloors : (List.range 146).map flo18 = ["+floors.join(",")+"] := by decide +kernel\n"+
    "/-- An interior marked degree attains the certified last bound. -/\n"+
    "theorem interior28 : has sheet28.liveMask 0 = true ∧ (sheet28.live 0).last = 1429354 ∧\n"+
    "    sheet28.bid.selected (-19) ⟨16,0,0,15,true⟩ false 0 0 = 1429354 := by decide +kernel\n"+
    "#print axioms originalDirections\n#print axioms originalFloors\n#print axioms interior28\n";
}

function emitEnd(names,f){
  const P="(fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)";
  return intro(names)+emitPins(f)+"theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 147 → "+P+" s := by\n"+
    chain(P,20,147,s=>"support"+s)+
    "theorem kernelChecked147 : Grid147.check bids147 = true := by\n"+
    "  apply Grid147.check_of_certified\n  intro s k lo hi\n"+
    "  exact allRowsValid s (by omega) hi k (by omega) (by omega) valid\n"+
    "theorem kernelCovered147 : Covered := Grid147.sound kernelChecked147\n"+
    "#print axioms kernelChecked147\n#print axioms kernelCovered147\n"+endNS;
}
function pack(codes){
  let word=0n;
  for(let j=codes.length-1;j>=0;--j){
    check(valid(codes[j],1,63),"selector outside six bits");
    word=(word<<6n)+I(codes[j]);
  }
  let tmp=word;
  for(const code of codes){check(I(code)===(tmp&63n),"pack mismatch");tmp>>=6n}
  return "0x"+word.toString(16);
}
// Each lane literal is independently reconstructed by Word.encode in Lean.
function inputColumns(save){
  const rows=[[],[]];
  for(let z=0;z<=19;z++)for(let b=0;b<=19-z;b++){
    const d=z+b,D=repair(19,z,b);
    const bill=d===19?38:Math.max(798-40*d+pos(d-b-6),
      d===17?136-2*b:d===16?208-5*b:d<=15?660-27*d-7*b:0);
    check(D===bill,"bill19 "+[z,b]);
    if(z===1)continue;
    for(let a=0;a<=b;a++)for(let w=0;w<=z;w++){
      const h=b-a,o=z-w,x=w-8,J=2*(h+o)*a+o*w;
      const F=2*(a+w)*b+w*z-(z===0?pos(16*a-D):0);
      const common={width:z+2*b,bill:D,unused:a===0?2*h:0};
      rows[0].push({...common,bare:-a,mark:-w,active:F-w,
        raw:J,targets:-a-w,floor:-2*b,miss:(22-d)*(21-d)*(20-d)/6-1});
      for(let e=0;e<=x;e++)for(let B=h;B<=b;B++)
        rows[1].push({...common,bare:h,mark:o,active:F-2*b-z-24-4*(146-d)+D,
          inactive:J-common.unused,hit:J,excess:x,tax:2*h+o,twice:2*h,fee:16+2*e+4*B,
          loss:2*e,height:3*e+2*B-22,early:8+a,h,b});
    }
  }
  const shared={bare:"x.bareFlow",mark:"x.markFlow",width:"x.width",active:"x.activeAt bill19 147"};
  const idle={...shared,bill:"bill19 x.d x.b",unused:"2*(x.unused:ℤ)",raw:"x.inactiveRaw",
    targets:"-(x.a:ℤ)-x.q",floor:"-2*(x.b:ℤ)",miss:"let t := 19-x.d; ((3+t)*(2+t)*(1+t)/6-1:ℕ)"};
  const live={...shared,inactive:"x.inactiveAt bill19 0",hit:"x.hitAt bill19 19 0",excess:"x.excess",
    tax:"2*(x.h:ℤ)+x.r",twice:"2*(x.h:ℤ)",fee:"16+2*y.2.1+4*y.2.2",loss:"2*y.2.1",
    height:"3*y.2.1+2*y.2.2-22",early:"8+(x.a:ℤ)"};
  const cols=[];
  for(const [on,features] of [[false,idle],[true,live]]){
    for(const [name,expr] of Object.entries(features)){
      const term=expr.includes("x.")?"let x := y.1; "+expr:expr;
      cols.push([on,(on?"on":"off")+name,"(fun y => "+term+")",y=>y[name]]);
    }
  }
  for(let r=-17;r<=11;r+=2){
    const idx=(r<0?"N"+(-r):"P"+r);
    for(const [name,key] of [["lateC","h"],["lateT","b"]])
      cols.push([true,name+idx,"("+name+" ("+r+"))",
        y=>Math.min(y.excess,pos(div(r-1+2*(11-y[key]),3)))]);
  }
  const imports=[];
  for(const [on,name,expr,fn] of cols){
    const xs=rows[+on].map(fn),r=Math.max(...xs.map(Math.abs));
    check(xs.length===(on?12376:8475),"rows");
    const hex=xs.reverse().map(v=>(v+r).toString(16).padStart(12,"0")).join("");
    const mod="PriceInput"+name;
    imports.push(mod);
    const code=intro(["PriceRows"])+
      "open Erdos151.GeneralLower.PaidDeletion.DirectBand Word\n"+
      "def "+name+" := column "+on+" "+expr+" "+r+" 0x"+hex+" (by decide) (by decide +kernel)\n";
    save(mod,code+"\nend Erdos151.PriceCheck.Replay\n");
  }
  // A missing cut has no evidence. The false flag rules it out in every
  // successful calculation that uses it.
  let code=intro([...imports,"PriceAxes"])+"open Word\n";
  for(const key of ["C","T"]){
    const field="late"+key;
    code+="def data"+key+" (r : ℤ) : Column true ("+field+" r) :=\n";
    for(let r=-17;r<=11;r+=2){
      const k=r<0?"N"+(-r):"P"+r;
      code+="  if h : r = "+r+" then "+field+k+".cast (by intro i; rw [h]) else\n";
    }
    code+="  ⟨0,0,false,by simp⟩\n";
  }
  code+="def inputs : Inputs where\n";
  for(const [_,name] of cols)if(!name.startsWith("late"))
    code+="  "+name+" := "+name+"\n";
  code+="  c := dataC\n  t := dataT\n";
  const bills=[];
  for(let d=0;d<=19;d++)for(let b=0;b<=d;b++)bills.push(repair(19,d-b,b));
  code+="theorem originalBills : ((List.range 20).flatMap fun d =>\n"+
    "    (List.range (d+1)).map (bill19 d)) = ["+bills.join(",")+"] := by decide +kernel\n"+
    "#print axioms originalBills\n";
  save("PriceInputs",code+endNS);
}
function compile147(data,f,save,allAxes=false,direct=false){
  check(Array.isArray(data.parameters)&&JSON.stringify(data.parameters)==="[19,147,20,16]","model mismatch");
  check(Array.isArray(data.directions)&&data.directions.length===61,"direction count");
  const T=data.directions.map(d=>tables(par,d,f));
  check(quoteBid(T[40].t)===quoteBid(engine(par,seed)),"unexpected direction 41");
  const columns=direct?T.map(t=>auditAxes(t,f)):undefined;
  const used=T.map(()=>({s:new Set(),k:new Set(),m:new Set(),wins:0}));
  const bestPerDirection=T.map(()=>({margin:negInf}));
  let worst=null,count=0,pairs=0,scores=0;
  const supports=[];
  for(let s=20;s<=147;s++){
    const words=[];
    for(let k=0;k<=s-20;k++){
      const codes=[];
      for(let m=-19;m<=11;m++){
        let v=negInf,ix=-1;
        for(let j=0;j<T.length;j++){
          const g=T[j].gap(s,k,m);
          if(g>v){ix=j;v=g}
          if(g>bestPerDirection[j].margin)bestPerDirection[j]={s,k,m,margin:g};
          scores++;
        }
        check(v>0n,`uncovered (${s},${k},${m}) with margin ${v}`);
        if(!worst||worst.margin>v)worst={s,k,m,direction:ix+1,margin:v};
        const w=used[ix];
        w.s.add(s);w.k.add(k);w.m.add(m);w.wins++;
        codes.push(ix+1);
        count++;
      }
      check(codes.length===31,"peak count");
      words.push(pack(codes));
      pairs++;
    }
    supports.push(words);
  }
  check(count===255936&&pairs===8256&&scores===15612096,"grid size");
  check(worst.margin===27514n&&T[40].gap(33,13,-10)===27514n,"baseline regression");
  check(T[27].last[-19]===1429354n,"interior maximum");
  check(worst.s===33&&worst.k===13&&worst.m===-10&&worst.direction===41,"limiting cell");
  const dirs=[],values=[];
  const indices=(low,n)=>Array.from({length:n},(_,i)=>low+i);
  for(let j=0;j<T.length;j++){
    const id=j+1,best=bestPerDirection[j],w=used[j];
    // Include at least one cell per original direction even if never a winner.
    w.s.add(best.s);w.k.add(best.k);w.m.add(best.m);
    const axes=allAxes?{s:indices(20,128),k:indices(0,128),m:indices(-19,31)}:w;
    dirs.push("PriceD"+id);
    values.push(sheet(id,T[j],axes));
    save(dirs[j],direction(id));
  }
  save("PriceSelect",emitSelector(dirs));
  save("PriceValues",emitValues(values));
  inputColumns(save);
  const names=supports.map((words,i)=>{
    const s=i+20,name="PriceS"+s;
    save(name,emitSupport(s,words));
    return name;
  });
  save("PriceAll",emitEnd(["PriceSelect",...names],f));
  return {count,pairs,scores,worst,allAxes,columns,directions:used.map((w,j)=>({
    s:allAxes?128:w.s.size,k:allAxes?128:w.k.size,m:allAxes?31:w.m.size,
    wins:w.wins,best:bestPerDirection[j]}))};
}
function recoverFloors(){
  // Independent integer recurrence from CheckCap18.py, edge_floors and SEEDS.
  const seeds={"5,14":20,"6,17":25,"7,19":25,"7,20":30,"8,22":30,"8,23":35,"8,26":52,"8,29":72,"9,24":30,"9,25":35,"10,27":35,"10,28":40,"11,29":35,"11,30":40,"11,49":182,"12,32":40,"12,33":45,"12,52":182,"13,34":40,"13,35":45};
  const F=[[0]], ceil=(n,d)=>Math.floor((n+d-1)/d);
  for(let c=1;c<=19;c++){
    const r=[0], prev=F[c-1];
    for(let m=1;m<=160;m++){
      if((c===5&&m===18)||(c===15&&m===99))break;
      const pts=[];
      for(let d=0;d<=Math.min(c,m-1);d++){
        const f=prev[m-1-d];
        if(f!==undefined)pts.push([d,2*(d*d+f)-m*d]);
      }
      let best=Infinity;
      for(const [d,y] of pts)if(y<=0){
        best=Math.min(best,ceil(m*d,2));
        for(const [a,t] of pts)if(a<d&&t>0)
          best=Math.min(best,ceil(m*(t*d-a*y),2*(t-y)));
      }
      const v=Math.max(best,seeds[c+","+m]??0,m<3?0:ceil(m*r[m-1],m-2));
      if(2*v>c*m)break;
      r.push(v);
    }
    F.push(r);
  }
  check(F.slice(14).map(r=>r.length).join(",")==="89,99,111,122,134,147","recurrence stops");
  const f=F[18];
  for(let i=112;i<=133;i++)check(f[i]===child(i),"recurrence at "+i);
  return f;
}

// Direct check of the column compression. Use the handoff host bill here.
// PricePin and the Lean column proofs compare against the imported definitions.
function auditAxes(tab,f){
  const {p,R,host}=tab.t;
  const off=Array(148).fill(negInf);
  let idleRows=0,liveRows=0,labels=0,ties=0,lastTests=0,anchorTests=0,preTests=0;
  for(let z=0;z<=19;z++)if(z!==1)for(let b=0;b+z<=19;b++)
    for(let a=0;a<=b;a++)for(let w=0;w<=z;w++){
      idleRows++;
      for(let s=20;s<=147;s++){
        const v=host(s,false,z,b,a,w);
        if(v>off[s])off[s]=v;
      }
    }
  for(let s=20;s<=147;s++)check(off[s]===tab.off[s],"inactive at "+s);
  for(let m=-19;m<=11;m++){
    let stay=negInf,pre=negInf,last=negInf,anchor=negInf;
    for(let z=8;z<=19;z++)for(let b=0;b+z<=19;b++)
      for(let a=0;a<=b;a++)for(let w=8;w<=z;w++){
        if(m===-19)liveRows++;
        const h=b-a,x=w-8;
        const base=host(0,true,z,b,a,w), tax=p.inactive*I(2*h+z-w);
        const slices=R.filter(j=>j.r>m).map(({r,A,T,S})=>{
          const c=Math.max(0,Math.min(x,Math.floor((r-1+2*(11-h))/3)));
          const d=Math.min(x,Math.max(0,Math.floor((3*x+2*b-22-r+3)/3)));
          return {r,early:8n*A+I(8+a)*T,late:I(c)*A+I(x-d)*T,S};
        });
        const late=slices.reduce((q,j)=>q+j.late,0n);
        const st=base+late+(2*h<=m+22?p.reserve:0n);
        if(st>stay)stay=st;
        const point=base-tax-p.paid*I(16+4*h)+late;
        if(2*h-22<=m){anchorTests++;if(point>anchor)anchor=point}
        for(let e=0;e<=x;e++)for(let B=h;B<=b;B++){
          labels++;
          const H=3*e+2*B-22, v=base-tax-p.paid*I(16+2*e+4*B);
          if(H===m)ties++;
          if(H<=m){
            lastTests++;
            check(2*h-22<=m&&v+late<=point,"last anchor");
            if(v+late>last)last=v+late;
          }
          if(m<=H){
            preTests++;
            let val=v-p.energy*I(2*e);
            for(const j of slices)val+=j.r<=H?j.early:j.late-I(2*e)*j.S;
            if(val>pre)pre=val;
          }
        }
      }
    check(stay===tab.stay[m]&&pre===tab.pre[m]&&last===tab.last[m]&&last===anchor,"live at "+m);
  }
  for(let k=0;k<=127;k++){
    const N=146-k,{d0,d1}=tab.degree(k);
    for(const tag of [false,true]){
      let best=negInf;
      for(let d=0;d<=19;d++){
        const z=I(N)*I(d)-2n*(I(d)**2n+I(f(Math.max(0,N-d-1))));
        const v=p.Z*z-I(d)*p.paid-(tag?0n:I(d)*p.inactive);
        if(v>best)best=v;
      }
      check(best===(tag?d1:d0),"degree at "+k);
    }
  }
  check(idleRows===8475&&liveRows===1365&&labels===383656&&ties===11440,"row inventory");
  return {idleRows,liveRows,labels,ties,lastTests,anchorTests,preTests};
}

function smoke(){
  const floors=recoverFloors();
  const packed=floors.slice().reverse().map(v=>v.toString(16).padStart(3,"0")).join("");
  const floor=parseChild("def flo18 := 0x"+packed);
  for(let i=0;i<134;i++)check(floor(i)===floors[i],"pack "+i);
  const raw=[seed,proposal,{...seed,G:seed.G-16}],T=raw.map(x=>tables(par,x,floor));
  const tally=Array(8).fill(0),known=Array(8).fill(0),samples=[];
  let pairs=0,cells=0;
  for(let s=20;s<=147;s++)for(let k=0;k<=s-20;k++){
    pairs++;
    for(let m=-19;m<=11;m++){
      const g=T.map(t=>t.gap(s,k,m));let mask=0;
      for(let i=0;i<3;i++){
        const t=T[i],{d0,d1}=t.degree(k);
        const upper=I(s-k-1)*t.stay[m]+I(k)*t.pre[m]+t.last[m]+I(147-s)*t.off[s]+
          2n*I(147-s)*d0+2n*I(s-k-1)*d1;
        check(g[i]===t.t.target(s,k,m)-upper,"axis error");
        if(g[i]>0n)mask|=1<<i;
      }
      if(k>=12&&k<=14)known[mask]++;
      if(!tally[mask]++)samples.push([s,k,m,mask,...g.map(String)]);
      cells++;
    }
  }
  const columns=T.map(t=>auditAxes(t,floor));
  check(tally.join(",")==="200152,21,1007,19,5,42,57,54633","three-bid regression");
  check(known.join(",")==="10434,2,9,3,0,0,6,241","22-floor regression");
  return {inputs:"independent recurrence with provisional sentinel 100000, demo bids only",
    pairs,cells,tally,known,samples,columns};
}

function demo() {
  const moved={...seed,G:seed.G-16};
  const T=[seed,proposal,moved].map(p=>tables(par,p,child));
  const cells=[[33,13,-10],[33,12,-9],[46,12,-8]];
  const margins=cells.map(args=>T.map(t=>t.gap(...args)));
  check(margins[0][0]===27514n && margins[0][1]===77148n,"limiting cell");
  check(margins[1][0]===52002n && margins[1][1]===-1289n,"lost cell");
  check(margins[2][0]===-64203n && margins[2][2]===16625n,"one move");
  let total=0,both=0,oldOnly=0,newOnly=0;
  for(let k=12;k<=14;k++)for(let s=20+k;s<=147;s++)for(let m=-19;m<=11;m++){
    const a=T[0].gap(s,k,m)>0n,b=T[1].gap(s,k,m)>0n;
    if(a&&b)both++;else if(a)oldOnly++;else if(b)newOnly++;
    total++;
  }
  check(total===10695&&both===244&&oldOnly===2&&newOnly===15,"slice");
  let positions=0;
  for(let s=20;s<=147;s++){
    for(let k=0;k<=s-20;k++){
      const v=Array.from({length:31},(_,i)=>1+(i+31*k+7*s)%61);
      const w=BigInt(pack(v));
      for(let m=-19;m<=11;m++){
        const j=m+19;
        check(Number((w>>I(j*6))&63n)===v[j],"decode");
        positions++;
      }
    }
  }
  const reject=f=>{let fail=false;try{f()}catch{fail=true}check(fail,"unexpected acceptance")};
  reject(()=>pack([0]));reject(()=>pack([64]));
  reject(()=>T[0].degree(11));reject(()=>T[0].degree(15));
  reject(()=>parseChild("def flo18 := 0xabc"));
  return {cells,margins,total,both,oldOnly,newOnly,syntheticSelectorPositions:positions};
}
function exercise(){
  let rejected=0;
  function fails(expected,g){try{g();throw Error("accepted")}catch(e){if(!e.message.includes(expected))throw e;rejected++}}
  const F=recoverFloors(),f=i=>i>=134?100000:F[i];
  // A repeated copy must fail at the first uncovered cell before any module is saved.
  const testInput={parameters:[19,147,20,16],directions:Array(61).fill(seed)};
  const save=()=>{throw Error("saved bad inputs")};
  fails("direction count",()=>compile147({...testInput,directions:testInput.directions.slice(1)},f,save));
  fails("model mismatch",()=>compile147({...testInput,parameters:[19,147,20,15]},f,save));
  fails("uncovered (20,0,-4)",()=>compile147(testInput,f,save));
  fails("sign or size",()=>engine(par,{paid:-1}));fails("sign or size",()=>engine(par,{"cs-9":-7}));fails("invalid price",()=>engine(par,{csx:1}));
  fails("missing child",()=>tables(par,seed,i=>i===115?undefined:f(i)).degree(12));
  return {rejected,demo:demo(),axes:smoke()};
}
function render(result){
  return JSON.stringify(result,(_,v)=>typeof v==="bigint"?v.toString():v,2)+"\n";
}
function main(){
  const fs=require("node:fs"),path=require("node:path");
  const args=process.argv.slice(2);
  if(args[0]==="--test"){process.stdout.write(render(exercise()));return}
  const opts=args.filter(x=>x.startsWith("--"));
  const paths=args.filter(x=>!x.startsWith("--"));
  const [out,prices,comparison]=paths;
  check(out&&(paths.length===1||paths.length===3)&&
    opts.every(x=>["--all-axes","--direct"].includes(x))&&(!opts.length||prices),
    "node Replay147.js NEW_DIRECTORY [prices147.json lean/Comparison19.lean [--all-axes] [--direct]]");
  check(!fs.existsSync(out),"output already exists");
  const files=new Map();
  const save=(name,source)=>{check(!files.has(name),"duplicate output");files.set(name,source)};
  const result=prices?compile147(JSON.parse(fs.readFileSync(prices,"utf8")),
    parseChild(fs.readFileSync(comparison,"utf8")),save,
    opts.includes("--all-axes"),opts.includes("--direct")):demo();
  fs.mkdirSync(out);
  for(const [name,src] of files)fs.writeFileSync(path.join(out,name+".lean"),src,{flag:"wx"});
  const json=render(result);
  fs.writeFileSync(path.join(out,"replay.json"),json,{flag:"wx"});
  process.stdout.write(json);
}
if(typeof module!=="undefined"&&require.main===module)main();
if(typeof module!=="undefined")module.exports={engine,tables,repair,chain};
