"use strict";
// Reuse the parametric generator. Only cap 20 enables the crossing price.
const {tables,repair,chain}=require("../Cap19Research/AdaptiveClosure/Replay147.js");
const fs=require("node:fs"),path=require("node:path");
const I=BigInt, pos=x=>Math.max(0,x), div=(x,y)=>Math.floor(x/y);
const valid=(v,l,h)=>Number.isSafeInteger(v)&&l<=v&&v<=h;
const check=(c,label)=>{if(!c) throw Error(label)};
const negInf=-(1n<<160n);
const par={C:20,n:162,q:20,beta:16,crossing:true};
function quoteBid(t){
  const {p,R}=t;
  const tuple=x=>"⟨"+x.join(", ")+"⟩";
  const cuts=R.map(({r})=>tuple([r,...["c","t","cs","ts"].map(k=>p[k+r]??0n)]));
  return tuple([tuple([..."u v inactive Z paid F G H root energy reserve".split(" ").map(k=>p[k]),
    "["+cuts.join(", ")+"]"]),p.bare]);
}
function intro(modules,ns=""){
  return modules.map(name=>"import "+name+"\n").join("")+
    "\nnamespace Erdos151.Cap20.Replay"+ns+"\nopen Erdos151.PriceCheck\n"+
    "set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n";
}
const endNS="\nend Erdos151.Cap20.Replay\n";
function sheet(id,t,w){
  const word=x=>"0x"+x.toString(16);
  const mask=xs=>word([...xs].reduce((a,i)=>a|(1n<<I(i)),0n));
  const packed=(xs,f)=>word([...xs].reduce((a,i)=>{
    const x=f(i)+100000000000000n;
    check(x>=0n&&x<(1n<<48n),"lane overflow");
    return a|(x<<I(48*i));
  },0n));
  const peaks=[...w.m].map(m=>m+21);
  const entries=[quoteBid(t.t),mask(w.s),mask(peaks),mask(w.k),
    packed(w.s,s=>t.off[s]),...["stay","pre","last"].map(key=>packed(peaks,i=>t[key][i-21])),
    ...["d0","d1"].map(key=>packed(w.k,k=>t.degree(k)[key])),
    ...["K","J"].map(key=>packed(peaks,i=>t[key][i-21]))];
  return "def sheet"+id+" : Sheet :=\n  ⟨"+entries.join(",\n   ")+"⟩\n";
}

function direction(id){
  let code=intro(["Inputs162","Values162"]);
  code+="theorem valid"+id+" : sheet"+id+".Valid inputs := by\n"+
    "  refine ⟨?_, ?_, ?_⟩\n"+
    "  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n"+
    "#print axioms valid"+id+"\n";
  return code+endNS;
}

function emitValues(values){
  let code=intro(["Sheet162"])+values.join("\n");
  // A balanced tree bounds the reduction depth. Each leaf is an original bid.
  function tree(l,h){
    if(l===h)return "sheet"+l;
    const mid=(l+h)>>1;
    return "(if j ≤ "+mid+" then "+tree(l,mid)+" else "+tree(mid+1,h)+")";
  }
  return code+"\ndef select : Selector := fun j => "+tree(1,81)+"\n"+endNS;
}

function emitSelector(dirs){
  let code=intro(dirs)+"theorem valid : ValidSelect select := by\n  intro j\n  unfold select\n";
  function proof(l,h,indent){
    if(l===h)return indent+"exact ⟨inputs,valid"+l+"⟩\n";
    const mid=(l+h)>>1;
    return indent+"split\n"+indent+"·\n"+proof(l,mid,indent+"  ")+indent+"·\n"+proof(mid+1,h,indent+"  ");
  }
  return code+proof(1,81,"  ")+"#print axioms valid\n"+endNS;
}

function emitSupport(s,words){
  check(words.length===s-19,"missing k row");
  let code=intro(["Values162"]);
  words.forEach((word,k)=>{
    code+="private theorem row"+s+"K"+k+" : ValidSelect select → GoodRow "+s+" "+k+" :=\n"+
      "  row_of_check select "+word+" "+s+" "+k+" (by decide) (by decide) (by decide +kernel)\n";
  });
  code+="theorem support"+s+" : ∀ k, 0 ≤ k → k ≤ "+(s-20)+" → ValidSelect select → GoodRow "+s+" k := by\n";
  code+=chain("(fun k => ValidSelect select → GoodRow "+s+" k)",0,s-20,k=>"row"+s+"K"+k);
  return code+"#print axioms support"+s+"\n"+endNS;
}

function pack(codes){
  let word=0n;
  for(let j=codes.length-1;j>=0;--j){
    check(valid(codes[j],1,127),"selector outside seven bits");
    word=(word<<7n)+I(codes[j]);
  }
  let tmp=word;
  for(const code of codes){check(I(code)===(tmp&127n),"pack mismatch");tmp>>=7n}
  return "0x"+word.toString(16);
}
// Each lane literal is independently reconstructed by Word.encode in Lean.
function inputColumns(save){
  const rows=[[],[]];
  for(let z=0;z<=20;z++)for(let b=0;b<=20-z;b++){
    const d=z+b,D=repair(20,z,b);
    const bill=d===20?40:Math.max(880-42*d+pos(d-b-6),
      d===18?144-2*b:d===17?221-5*b:d<=16?736-28*d-8*b:0);
    check(D===bill,"bill20 "+[z,b]);
    if(z===1)continue;
    for(let a=0;a<=b;a++)for(let w=0;w<=z;w++){
      const h=b-a,o=z-w,x=w-8,J=2*(h+o)*a+o*w;
      const F=2*(a+w)*b+w*z-(z===0?pos(16*a-D):0);
      const common={width:z+2*b,bill:D,unused:a===0?2*h:0};
      rows[0].push({...common,bare:-a,mark:-w,active:F-w,
        raw:J,targets:-a-w,floor:-2*b,miss:(23-d)*(22-d)*(21-d)/6-1});
      for(let e=0;e<=x;e++)for(let B=h;B<=b;B++)
        rows[1].push({...common,bare:h,mark:o,active:F-2*b-z-24-4*(161-d)+D,
          inactive:J-common.unused,hit:J,excess:x,tax:2*h+o,twice:2*h,fee:16+2*e+4*B,
          loss:2*e,height:3*e+2*B-24,cross:2*B-b-h,early:8+a,h,b});
    }
  }
  const shared={bare:"x.bareFlow",mark:"x.markFlow",width:"x.width",active:"x.activeAt bill20 162"};
  const idle={...shared,bill:"bill20 x.d x.b",unused:"2*(x.unused:ℤ)",raw:"x.inactiveRaw",
    targets:"-(x.a:ℤ)-x.q",floor:"-2*(x.b:ℤ)",miss:"let t := 20-x.d; ((3+t)*(2+t)*(1+t)/6-1:ℕ)"};
  const live={...shared,inactive:"x.inactiveAt bill20 0",hit:"x.hitAt bill20 20 0",excess:"x.excess",
    tax:"2*(x.h:ℤ)+x.r",twice:"2*(x.h:ℤ)",fee:"16+2*y.2.1+4*y.2.2",loss:"2*y.2.1",
    height:"3*y.2.1+2*y.2.2-24",cross:"2*y.2.2-x.b-x.h",early:"8+(x.a:ℤ)"};
  const cols=[];
  for(const [on,features] of [[false,idle],[true,live]]){
    for(const [name,expr] of Object.entries(features)){
      const term=expr.includes("x.")?"let x := y.1; "+expr:expr;
      cols.push([on,(on?"on":"off")+name,"(fun y => "+term+")",y=>y[name]]);
    }
  }
  for(let j=0;j<3;j++){
    cols.push([true,"rawCP"+j,"(rawC "+j+")",y=>div(j-1+2*(12-y.h),3)]);
    cols.push([true,"rawTP"+j,"(rawT "+j+")",y=>div(3*y.excess+2*y.b-24-j+3,3)]);
  }
  const imports=[];
  for(const [on,name,expr,fn] of cols){
    const xs=rows[+on].map(fn),r=Math.max(...xs.map(Math.abs));
    check(xs.length===(on?18564:10206),"rows");
    const hex=xs.reverse().map(v=>(v+r).toString(16).padStart(12,"0")).join("");
    const mod="Col162"+name;
    imports.push(mod);
    const code=intro([name.startsWith("raw")?"Threshold162":"Rows162"])+
      "open Erdos151.GeneralLower.PaidDeletion.DirectBand Word\n"+
      "def "+name+" := column "+on+" "+expr+" "+r+" 0x"+hex+" (by decide) (by decide +kernel)\n";
    save(mod,code+"\nend Erdos151.Cap20.Replay\n");
  }
  // A missing cut has no evidence. The false flag rules it out in every
  // successful calculation that uses it.
  let code=intro([...imports,"Axes162"])+"open Word\n";
  for(const key of ["C","T"]){
    const field="raw"+key;
    code+="def data"+key+" (r : ℤ) : Column true ("+field+" r) :=\n";
    for(let r=0;r<3;r++){
      const k="P"+r;
      code+="  if h : r = "+r+" then "+field+k+".cast (by intro i; rw [h]) else\n";
    }
    code+="  ⟨0,0,false,by simp⟩\n";
  }
  code+="def inputs : Inputs where\n";
  for(const [_,name] of cols)if(!name.startsWith("raw"))
    code+="  "+name+" := "+name+"\n";
  code+="  c := capacityC onexcess dataC\n  t := capacityT onexcess dataT\n";
  const bills=[];
  for(let d=0;d<=20;d++)for(let b=0;b<=d;b++)bills.push(repair(20,d-b,b));
  code+="theorem originalBills : ((List.range 21).flatMap fun d =>\n"+
    "    (List.range (d+1)).map (bill20 d)) = ["+bills.join(",")+"] := by decide +kernel\n"+
    "#print axioms originalBills\n";
  save("Inputs162",code+endNS);
}
function emitEnd(names){
  const P="(fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)";
  return intro(names)+"theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 162 → "+P+" s := by\n"+
    chain(P,20,162,s=>"support"+s)+
    "theorem covered162 : Covered := by\n"+
    "  intro s k lo hi\n"+
    "  exact allRowsValid s (by omega) hi k (by omega) (by omega) valid\n"+
    "#print axioms covered162\n"+endNS;
}
function compile162(data,f,save){
  check(Array.isArray(data.parameters)&&JSON.stringify(data.parameters)==="[20,162,20,16]","model mismatch");
  check(Array.isArray(data.directions)&&data.directions.length===81,"direction count");
  const T=data.directions.map(d=>tables(par,d,f));
  const used=T.map(()=>({s:new Set(),k:new Set(),m:new Set(),wins:0}));
  const bestPerDirection=T.map(()=>({margin:negInf}));
  let worst=null,count=0,pairs=0,scores=0;
  const supports=[];
  for(let s=20;s<=162;s++){
    const words=[];
    for(let k=0;k<=s-20;k++){
      const codes=[];
      for(let m=-21;m<=12;m++){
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
      check(codes.length===34,"peak count");
      words.push(pack(codes));
      pairs++;
    }
    supports.push(words);
  }
  check(count===350064&&pairs===10296&&scores===28355184,"grid size");
  check(worst.margin===35395n&&worst.s===67&&worst.k===25&&worst.m===-15,"minimum margin");
  const dirs=[],values=[];
  for(let j=0;j<T.length;j++){
    const id=j+1,best=bestPerDirection[j],w=used[j];
    // Include at least one cell per original direction even if never a winner.
    w.s.add(best.s);w.k.add(best.k);w.m.add(best.m);
    dirs.push("Dir162_"+id);
    values.push(sheet(id,T[j],w));
    save(dirs[j],direction(id));
  }
  save("Select162",emitSelector(dirs));
  save("Values162",emitValues(values));
  inputColumns(save);
  const names=supports.map((words,i)=>{
    const s=i+20,name="Support162_"+s;
    save(name,emitSupport(s,words));
    return name;
  });
  save("All162",emitEnd(["Select162",...names]));
  return {count,pairs,scores,worst,directions:used.map((w,j)=>({
    s:w.s.size,k:w.k.size,m:w.m.size,
    wins:w.wins,best:bestPerDirection[j]}))};
}
function main(out){
  const src=fs.readFileSync(path.join(__dirname,"lean/Comparison20.lean"),"utf8");
  const hex=/entry 0x([0-9A-F]+)/.exec(src)[1];
  check(hex.length===3*147,"child floor length");
  const floor=m=>m>=147?100000:parseInt(hex.slice(438-3*m,441-3*m),16);
  const data=JSON.parse(fs.readFileSync(path.join(__dirname,"prices162.json"),"utf8"));
  fs.mkdirSync(out);
  const save=(name,source)=>fs.writeFileSync(path.join(out,name+".lean"),source,{flag:"wx"});
  const result=compile162(data,floor,save);
  fs.writeFileSync(path.join(out,"replay.json"),
    JSON.stringify(result,(_,v)=>typeof v==="bigint"?v.toString():v,2)+"\n");
  console.log(result.count,result.scores,result.worst);
}
if(require.main===module)main(process.argv[2]);
