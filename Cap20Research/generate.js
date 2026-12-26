"use strict";
// Kernel-certificate emitter for the parametric crossing-price checker.
const {tables,repair,chain}=require("../Cap19Research/AdaptiveClosure/Replay147.js");
const fs=require("node:fs"),path=require("node:path");
const I=BigInt, pos=x=>Math.max(0,x), div=(x,y)=>Math.floor(x/y);
const valid=(v,l,h)=>Number.isSafeInteger(v)&&l<=v&&v<=h;
const check=(c,label)=>{if(!c) throw Error(label)};
const negInf=-(1n<<160n);
function generate(root,out,spec){
const {C,n,childLimit,directions,bits,margin,cell,billAt,labels,rowsIdle}=spec;
const par={C,n,q:20,beta:16,crossing:true};
const width=C-8, offset=2*width-3, mask=(1n<<I(bits))-1n;
check(directions<=mask,"selector too narrow");

function quoteBid(t){
  const {p,R}=t;
  const tuple=x=>"⟨"+x.join(", ")+"⟩";
  const cuts=R.map(({r})=>tuple([r,...["c","t","cs","ts"].map(k=>p[k+r]??0n)]));
  return tuple([tuple([..."u v inactive Z paid F G H root energy reserve".split(" ").map(k=>p[k]),
    "["+cuts.join(", ")+"]"]),p.bare]);
}
function intro(modules,ns=""){
  return modules.map(name=>"import "+name+"\n").join("")+
    "\nnamespace Erdos151.Cap"+C+".Replay"+ns+"\nopen Erdos151.PriceCheck\n"+
    "set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n";
}
const endNS="\nend Erdos151.Cap"+C+".Replay\n";
function sheet(id,t,w){
  const word=x=>"0x"+x.toString(16);
  const mask=xs=>word([...xs].reduce((a,i)=>a|(1n<<I(i)),0n));
  const packed=(xs,f)=>word([...xs].reduce((a,i)=>{
    const x=f(i)+100000000000000n;
    check(x>=0n&&x<(1n<<48n),"lane overflow");
    return a|(x<<I(48*i));
  },0n));
  const peaks=[...w.m].map(m=>m+offset);
  const entries=[quoteBid(t.t),mask(w.s),mask(peaks),mask(w.k),
    packed(w.s,s=>t.off[s]),...["stay","pre","last"].map(key=>packed(peaks,i=>t[key][i-offset])),
    ...["d0","d1"].map(key=>packed(w.k,k=>t.degree(k)[key])),
    ...["K","J"].map(key=>packed(peaks,i=>t[key][i-offset]))];
  return "def sheet"+id+" : Sheet :=\n  ⟨"+entries.join(",\n   ")+"⟩\n";
}

function direction(id){
  let code=intro(["Inputs"+n,"Values"+n]);
  code+="theorem valid"+id+" : sheet"+id+".Valid inputs := by\n"+
    "  refine ⟨?_, ?_, ?_⟩\n"+
    "  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n"+
    "#print axioms valid"+id+"\n";
  return code+endNS;
}

function emitValues(values){
  let code=intro(["Sheet"+n])+values.join("\n");
  // A balanced tree bounds the reduction depth. Each leaf is an original bid.
  function tree(l,h){
    if(l===h)return "sheet"+l;
    const mid=(l+h)>>1;
    return "(if j ≤ "+mid+" then "+tree(l,mid)+" else "+tree(mid+1,h)+")";
  }
  return code+"\ndef select : Selector := fun j => "+tree(1,directions)+"\n"+endNS;
}

function emitSelector(dirs){
  let code=intro(dirs)+"theorem valid : ValidSelect select := by\n  intro j\n  unfold select\n";
  function proof(l,h,indent){
    if(l===h)return indent+"exact ⟨inputs,valid"+l+"⟩\n";
    const mid=(l+h)>>1;
    return indent+"split\n"+indent+"·\n"+proof(l,mid,indent+"  ")+indent+"·\n"+proof(mid+1,h,indent+"  ");
  }
  return code+proof(1,directions,"  ")+"#print axioms valid\n"+endNS;
}

function emitSupport(s,words){
  check(words.length===s-19,"missing k row");
  let code=intro(["Values"+n]);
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
    check(valid(codes[j],1,Number(mask)),"selector out of range");
    word=(word<<I(bits))+I(codes[j]);
  }
  let tmp=word;
  for(const code of codes){check(I(code)===(tmp&mask),"pack mismatch");tmp>>=I(bits)}
  return "0x"+word.toString(16);
}
// Keep Lean's parsing cost bounded on long columns. Assemble the
// unsigned words before casting to Int. Each leaf holds <= 2048 digits.
function literal(hex){
  if(hex.length<=2048)return "0x"+hex;
  const i=Math.floor(hex.length/2);
  return "(("+literal(hex.slice(0,i))+" <<< "+(4*(hex.length-i))+") + "+literal(hex.slice(i))+")";
}
// Each lane literal is independently reconstructed by Word.encode in Lean.
function inputColumns(save){
  const rows=[[],[]];
  for(let z=0;z<=C;z++)for(let b=0;b<=C-z;b++){
    const d=z+b,D=repair(C,z,b);
    const bill=billAt(d,b);
    check(D===bill,"bill"+C+" "+[z,b]);
    if(z===1)continue;
    for(let a=0;a<=b;a++)for(let w=0;w<=z;w++){
      const h=b-a,o=z-w,x=w-8,J=2*(h+o)*a+o*w;
      const F=2*(a+w)*b+w*z-(z===0?pos(16*a-D):0);
      const common={width:z+2*b,bill:D,unused:a===0?2*h:0};
      rows[0].push({...common,bare:-a,mark:-w,active:F-w,
        raw:J,targets:-a-w,floor:-2*b,miss:(C+3-d)*(C+2-d)*(C+1-d)/6-1});
      for(let e=0;e<=x;e++)for(let B=h;B<=b;B++)
        rows[1].push({...common,bare:h,mark:o,active:F-2*b-z-24-4*(n-1-d)+D,
          inactive:J-common.unused,hit:J,excess:x,tax:2*h+o,twice:2*h,fee:16+2*e+4*B,
          loss:2*e,height:3*e+2*B-2*width,cross:2*B-b-h,early:8+a,h,b});
    }
  }
  const shared={bare:"x.bareFlow",mark:"x.markFlow",width:"x.width",active:"x.activeAt bill"+C+" "+n};
  const idle={...shared,bill:"bill"+C+" x.d x.b",unused:"2*(x.unused:ℤ)",raw:"x.inactiveRaw",
    targets:"-(x.a:ℤ)-x.q",floor:"-2*(x.b:ℤ)",miss:"let t := "+C+"-x.d; ((3+t)*(2+t)*(1+t)/6-1:ℕ)"};
  const live={...shared,inactive:"x.inactiveAt bill"+C+" 0",hit:"x.hitAt bill"+C+" "+C+" 0",excess:"x.excess",
    tax:"2*(x.h:ℤ)+x.r",twice:"2*(x.h:ℤ)",fee:"16+2*y.2.1+4*y.2.2",loss:"2*y.2.1",
    height:"3*y.2.1+2*y.2.2-"+(2*width)+"",cross:"2*y.2.2-x.b-x.h",early:"8+(x.a:ℤ)"};
  const cols=[];
  for(const [on,features] of [[false,idle],[true,live]]){
    for(const [name,expr] of Object.entries(features)){
      const term=expr.includes("x.")?"let x := y.1; "+expr:expr;
      cols.push([on,(on?"on":"off")+name,"(fun y => "+term+")",y=>y[name]]);
    }
  }
  for(let j=0;j<3;j++){
    cols.push([true,"rawCP"+j,"(rawC "+j+")",y=>div(j-1+2*(width-y.h),3)]);
    cols.push([true,"rawTP"+j,"(rawT "+j+")",y=>div(3*y.excess+2*y.b-2*width-j+3,3)]);
  }
  const imports=[];
  for(const [on,name,expr,fn] of cols){
    const xs=rows[+on].map(fn),r=Math.max(...xs.map(Math.abs));
    check(xs.length===(on?labels:rowsIdle),"rows");
    const hex=xs.reverse().map(v=>(v+r).toString(16).padStart(12,"0")).join("");
    const mod="Col"+n+name;
    imports.push(mod);
    if(on && spec.blocks){
      const deps=["Blocks"+n];
      if(name.startsWith("raw"))deps.push("Threshold"+n);
      let code=intro(deps)+"open Erdos151.GeneralLower.PaidDeletion.DirectBand Word\n";
      let end=hex.length;
      const pieces=spec.blocks.map((len,i)=>{
        const start=end-12*len;
        check(start>=0 && start<end,"bad column split");
        const word="(("+literal(hex.slice(start,end))+" : ℕ) : ℤ)";
        end=start;
        code+="private def "+name+i+" := part "+expr+" "+r+" z"+i+" "+word+" (by decide +kernel)\n";
        return name+i;
      });
      check(end===0,"unconsumed column lanes");
      code+="def "+name+" := liveColumn "+pieces.join(" ")+" (by decide)\n";
      save(mod,code+endNS);
      continue;
    }
    const code=intro([name.startsWith("raw")?"Threshold"+n:"Rows"+n])+
      "open Erdos151.GeneralLower.PaidDeletion.DirectBand Word\n"+
      "def "+name+" := column "+on+" "+expr+" "+r+" 0x"+hex+" (by decide) (by decide +kernel)\n";
    save(mod,code+"\nend Erdos151.Cap"+C+".Replay\n");
  }
  // A missing cut has no evidence. The false flag rules it out in every
  // successful calculation that uses it.
  let code=intro([...imports,"Axes"+n])+"open Word\n";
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
  for(let d=0;d<=C;d++)for(let b=0;b<=d;b++)bills.push(repair(C,d-b,b));
  code+="theorem originalBills : ((List.range "+(C+1)+").flatMap fun d =>\n"+
    "    (List.range (d+1)).map (bill"+C+" d)) = ["+bills.join(",")+"] := by decide +kernel\n"+
    "#print axioms originalBills\n";
  save("Inputs"+n,code+endNS);
}
function emitEnd(names){
  const P="(fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)";
  return intro(names)+"theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ "+n+" → "+P+" s := by\n"+
    chain(P,20,n,s=>"support"+s)+
    "theorem covered"+n+" : Covered := by\n"+
    "  intro s k lo hi\n"+
    "  exact allRowsValid s (by omega) hi k (by omega) (by omega) valid\n"+
    "#print axioms covered"+n+"\n"+endNS;
}
function compileGrid(data,f,save){
  check(Array.isArray(data.parameters)&&JSON.stringify(data.parameters)===JSON.stringify([C,n,20,16]),"model mismatch");
  check(Array.isArray(data.directions)&&data.directions.length===directions,"direction count");
  const T=data.directions.map(d=>tables(par,d,f));
  const used=T.map(()=>({s:new Set(),k:new Set(),m:new Set(),wins:0}));
  const bestPerDirection=T.map(()=>({margin:negInf}));
  let worst=null,count=0,pairs=0,scores=0;
  const supports=[];
  for(let s=20;s<=n;s++){
    const words=[];
    for(let k=0;k<=s-20;k++){
      const codes=[];
      for(let m=-offset;m<=width;m++){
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
      check(codes.length===width+offset+1,"peak count");
      words.push(pack(codes));
      pairs++;
    }
    supports.push(words);
  }
  check(pairs===(n-19)*(n-18)/2 && count===pairs*(width+offset+1) &&
    scores===count*directions,"grid size");
  check(worst.margin===margin && [worst.s,worst.k,worst.m].every((v,i)=>v===cell[i]),"minimum margin");
  const dirs=[],values=[];
  for(let j=0;j<T.length;j++){
    const id=j+1,best=bestPerDirection[j],w=used[j];
    // Include at least one cell per original direction even if never a winner.
    w.s.add(best.s);w.k.add(best.k);w.m.add(best.m);
    dirs.push("Dir"+n+"_"+id);
    values.push(sheet(id,T[j],w));
    save(dirs[j],direction(id));
  }
  save("Select"+n,emitSelector(dirs));
  save("Values"+n,emitValues(values));
  inputColumns(save);
  const names=supports.map((words,i)=>{
    const s=i+20,name="Support"+n+"_"+s;
    save(name,emitSupport(s,words));
    return name;
  });
  save("All"+n,emitEnd(["Select"+n,...names]));
  return {count,pairs,scores,worst,directions:used.map((w,j)=>({
    s:w.s.size,k:w.k.size,m:w.m.size,
    wins:w.wins,best:bestPerDirection[j]}))};
}
  const src=fs.readFileSync(path.join(root,"lean/Comparison"+C+".lean"),"utf8");
  const hex=/entry 0x([0-9A-F]+)/.exec(src)[1];
  check(hex.length===3*childLimit,"child floor length");
  const floor=m=>m>=childLimit?100000:parseInt(hex.slice(3*(childLimit-m-1),3*(childLimit-m)),16);
  const data=JSON.parse(fs.readFileSync(path.join(root,"prices"+n+".json"),"utf8"));
  fs.mkdirSync(out);
  const save=(name,source)=>fs.writeFileSync(path.join(out,name+".lean"),source,{flag:"wx"});
  const result=compileGrid(data,floor,save);
  fs.writeFileSync(path.join(out,"replay.json"),
    JSON.stringify(result,(_,v)=>typeof v==="bigint"?v.toString():v,2)+"\n");
  console.log(result.count,result.scores,result.worst);
}
module.exports={generate};

if(require.main===module)generate(__dirname,process.argv[2],{
  C:20, n:162, childLimit:147, directions:81, bits:7,
  margin:35395n, cell:[67,25,-15], labels:18564, rowsIdle:10206,
  billAt:(d,b)=>d===20?40:Math.max(880-42*d+pos(d-b-6),
    d===18?144-2*b:d===17?221-5*b:d<=16?736-28*d-8*b:0)
});
