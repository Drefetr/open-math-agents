"use strict";
const {generate}=require("../Cap20Research/generate.js");
generate(__dirname,process.argv[2],{
  C:21, n:179, childLimit:160, directions:52, bits:6,
  margin:29392n, cell:[80,37,-23], labels:27132, rowsIdle:12188,
  blocks:[6969,6765,6384,7014],
  billAt:(d,b)=>d===21?42:Math.max(966-44*d+Math.max(0,d-b-6),
    d===19?152-2*b:d===18?234-5*b:d<=17?816-30*d-8*b:0)
});
