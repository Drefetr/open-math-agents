"use strict";
// Standalone ECMAScript. No files, packages, solver or network required.
function check(ok) { if (!ok) throw Error("check failed"); }
const range = n => Array.from({length:n}, (_,i) => i);
const meet = (x,y) => x.some(v => y.includes(v));
const digits = s => Array.from(s, c => parseInt(c, 16));
const six = ["125","034","03","12","15","04"];
const eleven = ["478","3489A","489","167","0126","6A","3459","039","012","1267","15"];
const ports = ["3d","32","c3","c1","d4","dd","2c","d2","4c","1d","cc"];

// Graphs use integer labels. Rows to the old graph are installed separately.
function graph(n) { return range(n).map(() => []); }
function join(g,x,y) {
  check(x !== y && !g[x].includes(y));
  g[x].push(y);
  g[y].push(x);
}
function read(table) {
  const g = table.map(digits);
  for (const [u,row] of g.entries())
    for (const v of row) check(v !== u && g[v].includes(u));
  return g;
}
function triangles(g) {
  for (const [u,row] of g.entries())
    for (const v of row) check(!meet(row, g[v]));
}
function subsets(g, visit) {
  for (let m=0; m < 2**g.length; m++) {
    const s = range(g.length).filter(i => m & (1<<i));
    if (s.every(i => !meet(g[i], s))) visit(s);
  }
}
function tally(hist,k) { hist[k]=(hist[k]||0)+1; }
function sixPair() {
  const g=read(six).concat(read(six).map(row => row.map(x => x+6)));
  for (let i=0; i<4; i++) join(g,i,6+[3,2,0,1][i]);
  triangles(g);
  const hist=[];
  subsets(g, s => {
    const a=s.filter(i=>i<6), b=s.filter(i=>i>=6).map(i=>i-6);
    tally(hist,s.length);
    check(a.length+b.length<=5);
    for (const t of [a,b]) {
      check(t.length<=3);
      if (t.length===3) check(["034","125"].includes(t.join("")));
      if (t.length>=2) {
        check(meet(t,[0,1,4,5]));
        check(meet(t,[2,3,4,5]));
      }
    }
  });
  console.log("two gadgets", hist.join(" "));
}
function elevenSites() {
  const g=read(eleven), hist=[], exceptions=[];
  triangles(g);
  for (const [i,row] of g.entries()) {
    for (const j of row) for (const k of [0,1]) {
      const x=ports[i][k], y=ports[j][k];
      check(x!==y);
      if (x<"5" && y<"5") check("12 13 24 34".includes([x,y].sort().join("")));
    }
  }
  for (const r of ports) if (r[0]<"5" && r[1]<"5") check(r==="32");
  subsets(g, s => {
    tally(hist,s.length);
    const sides=[0,1].map(k=>s.map(i=>ports[i][k]));
    const base=1+sides.filter(t=>meet(t,["c","d"])).length;
    if (s.length<=base) return;
    const both=sides.map(t=>t.includes("c") && t.includes("d"));
    const common="1234".split("").filter(c=>sides.every(t=>t.includes(c)));
    check(s.length===base+1 && both.some(Boolean) && common.length>0 ||
          s.length===base+2 && both.every(Boolean) && common.includes("1") && common.includes("4"));
    const name=s.map(x=>x.toString(16).toUpperCase()).join("");
    exceptions.push(name);
  });
  console.log("eleven sites",hist.join(" "));
  console.log("extra refills",exceptions.join(" "));
}

// Verify the literal assignment table in the proof independently.
// Extend ordered independent lists instead of iterating bit masks.
function assignmentTable() {
  const rows = [
    ["L1", "0359 3459 3489 3589 349A"],
    ["L2", "1267 267A 678A"],
    ["L3", "0125 0235 127 1257"],
    ["L4", "3458 348A 478A 489A"],
    ["R1", "039A 389A"],
    ["R2", "016 0126"],
    ["R3", "023A 026A"],
    ["R4", "4578 4589"],
    ["L1 R4", "34589 3489A"]
  ];
  const table = new Map();
  for (const [requests,names] of rows)
    for (const name of names.split(" ")) {
      check(!table.has(name));
      table.set(name,requests.split(" "));
    }
  const names="0123456789A";
  function grow(chosen, start, left, right) {
    const can = s => s.includes("c") || s.includes("d");
    const need = chosen.length - 1 - Number(can(left)) - Number(can(right));
    const claims = table.get(chosen) || [];
    check(Math.max(0, need) === claims.length);
    for (const [side,i] of claims) {
      const column = side==="L" ? left : right;
      check(column.includes("c") && column.includes("d"));
      check(left.includes(i) && right.includes(i));
    }
    if (claims.length>1) check(claims.join(" ")==="L1 R4");
    table.delete(chosen);
    for (let i=start;i<11;i++) {
      if ([...chosen].some(j => eleven[i].includes(j))) continue;
      grow(chosen+names[i],i+1,left+ports[i][0],right+ports[i][1]);
    }
  }
  grow("",0,"","");
  check(!table.size);
}

// A second calculation finds all independent sets by excluding or
// including a vertex. It also works on whole constructed graphs.
function counts(g) {
  const visit = vs => {
    if (!vs.length) return [1];
    const u=vs[0], rest=vs.slice(1), a=visit(rest);
    const b=visit(rest.filter(v=>!g[u].includes(v)));
    b.forEach((n,i)=>{ a[i+1]=(a[i+1]||0)+n; });
    return a;
  };
  triangles(g);
  return visit(range(g.length));
}
function add(g,ns) {
  const i=g.length;
  g.push([]);
  for (const v of ns) join(g,i,v);
  return i;
}
function match(g,x,y) {
  const row=[...g[x],...g[y]];
  join(g,x,y);
  add(g,row);
}
function install(g,table,rows) {
  const off=g.length;
  for (const row of rows) add(g,row);
  for (const [i,row] of read(table).entries())
    for (const j of row) if (i<j) join(g,off+i,off+j);
  return off;
}
function report(name,g,expected) {
  const h=counts(g);
  check(h.length===expected+1);
  console.log(name,"n",g.length,"alpha",h.length-1,"independent sets",h.reduce((a,b)=>a+b));
}

// Eight-cycle plus antipodes. Remove 0,1 and use 4,5 as witnesses.
// Remaining 2,...,7 have endpoint rows {4,7},{2,5}, witnesses
// with outer rows {3},{6} and anchors 3,6.
function cycleExterior(g) {
  const b=g.length-2;
  for (let i=2;i<=7;i++) add(g,[]);
  for (let i=2;i<7;i++) join(g,b+i,b+i+1);
  join(g,b+2,b+6);
  join(g,b+3,b+7);
  const r=add(g,[b+3]), s=add(g,[b+6,r]);
  return {r,s,C:[b+4,b+7],D:[b+2,b+5],x:b+3,y:b+6};
}
function doubleExample() {
  const g=[], p=cycleExterior(g), q=cycleExterior(g);
  const C=(u,t)=>u.C.concat(t), D=(u,t)=>u.D.concat(t);
  const test=g.map(row=>row.slice());
  for (const u of [p,q]) {
    const a=add(test,C(u,u.r)), b=add(test,C(u,u.s));
    add(test,D(u,u.s).concat(a));
    add(test,D(u,u.r).concat(b));
  }
  report("two expanded inputs",test,8);
  match(g,p.x,q.x);
  match(g,p.y,q.y);
  function part(a,b,c,d) {
    return install(g,six,[a.concat(q.x),b.concat(q.y),c.concat(p.y),
                          d.concat(p.x),a.concat(c),b.concat(d)]);
  }
  const i=part(C(p,p.r),D(p,p.s),C(q,q.r),D(q,q.s));
  const j=part(C(p,p.s),D(p,p.r),C(q,q.s),D(q,q.r));
  for (let k=0;k<4;k++) join(g,i+k,j+[3,2,0,1][k]);
  report("double example",g,8);
}

// Two copies of a tree with edges cd, cz_i, z_i t_i, i=1,...,4.
// Remove c,d and match the t_i. Each exposed d row is empty.
function elevenExample() {
  const g=graph(16);
  for (let i=0;i<8;i++) join(g,i,8+i);
  for (let i=0;i<4;i++) match(g,8+i,12+i);
  function row(x,b) {
    if (x==="c") return range(4).map(i=>b+i);
    if (x==="d") return [];
    return [b+7+Number(x)];
  }
  install(g,eleven,ports.map(t=>row(t[0],0).concat(row(t[1],4))));
  report("eleven example",g,11);
}
sixPair();
elevenSites();
assignmentTable();
console.log("recursive eleven",counts(read(eleven)).join(" "));
doubleExample();
elevenExample();
