import{mkdirSync,readdirSync,readFileSync,writeFileSync}from"node:fs";
const I=process.env.MAKEFUN_INPUT_DIR??"/input",O=process.env.MAKEFUN_OUTPUT_DIR??"/output";
const D={e:"#DIV/0!"},V={e:"#VALUE!"},R={e:"#REF!"},Q={e:"#NAME?"},A={e:"#N/A"},U={e:"#NUM!"},C={e:"#CIRC!"};
const E=v=>v&&typeof v=="object"&&typeof v.e=="string";
const fn=x=>isFinite(x)?x:U;
const NR=/^\s*([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const TOK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const P={"=":1,"<>":1,"<":1,">":1,"<=":1,">=":1,"&":2,"+":3,"-":3,"*":4,"/":4,"^":5};
const EP=Date.UTC(1899,11,30);
function Z(d,l){const y=[];let j=0;while(j<d.length){TOK.lastIndex=j;const m=TOK.exec(d);if(!m)break;j=TOK.lastIndex;y.push(m);}let i=0;const s=[],h=[];const k=v=>y[i]!=null&&y[i][5]==v;const f=v=>({c:v.charCodeAt(0)-64,r:+v.slice(1)});const p=()=>{const t=y[i++];if(t[1]!=null)return["l",+t[1]];if(t[2]!=null)return["l",t[2].slice(1,-1).replaceAll('""','"')];if(t[3]!=null){const[a,b]=t[3].replaceAll("$","").split(":");if(b==null){const c=f(a),n=["r",c.c,c.r];s.push(n);return n;}const c=f(a),e=f(b),n=["g",Math.min(c.c,e.c),Math.min(c.r,e.r),Math.max(c.c,e.c),Math.max(c.r,e.r)];h.push(n);return n;}if(t[4]!=null){const w=t[4].toUpperCase();if(k("(")){i++;const a=[];if(!k(")")){a.push(x(1));while(k(",")){i++;a.push(x(1));}}i++;return["f",w,a];}if(w==="TRUE")return["l",!0];if(w==="FALSE")return["l",!1];return["m",w];}if(t[5]==="("){const e=x(1);i++;return e;}};const o=()=>{let a;if(k("-")||k("+")){const v=y[i++][5];a=["n",v,o()];}else a=p();while(k("%")){i++;a=["p",a];}return a;};const x=m=>{let a=o();while(y[i]&&P[y[i][5]]>=m){const v=y[i++][5];a=["b",v,a,x(P[v]+1)];}return a;};l.ast=x(1);l.singles=s;l.rects=h;}
const N=v=>{if(typeof v=="string"){const m=NR.exec(v);if(!m)throw V;return m[2]?+m[1]/100:+m[1];}if(E(v))throw v;return typeof v=="number"?v:v===null?0:v?1:0;};
const T=v=>{if(typeof v=="string")return v;if(v===null)return"";if(E(v))throw v;if(typeof v=="boolean")return v?"TRUE":"FALSE";return v===0?"0":+v.toPrecision(15)+"";};
const B=v=>{if(typeof v=="boolean")return v;if(E(v))throw v;if(v===null)return false;if(typeof v=="number")return v!==0;const u=v.toUpperCase();if(u==="TRUE"||u==="FALSE")return u==="TRUE";throw V;};
const L=v=>typeof v=="number"?0:typeof v=="string"?1:2;
const J=(a,b)=>{if(E(a))throw a;if(E(b))throw b;if(a==null)a=[0,"",false][L(b)];if(b==null)b=[0,"",false][L(a)];const ra=L(a),rb=L(b);if(ra!==rb)return ra<rb?-1:1;if(ra===1){const la=a.toLowerCase(),lb=b.toLowerCase();return la<lb?-1:la>lb?1:0;}return a<b?-1:a>b?1:0;};
function Y(text){const w=new Map();for(const l of text.trimEnd().split("\n")){const b=l.indexOf("\t"),q=l.slice(0,b),n=l.slice(b+1),c=q.charCodeAt(0)-64,r=+q.slice(1),m=n[0]==="=",e={ref:q,c,r,formula:m};if(m)Z(n.slice(1),e);else e.value=n[0]==="'"?n.slice(1):n==="TRUE"?!0:n==="FALSE"?!1:/^-?\d+(\.\d+)?$/.test(n)?+n:n;w.set(r*32+c,e);}const v=[...w.values()].filter(x=>x.formula);for(const f of v){const o=new Set();for(const s of f.singles){const g=w.get(s[2]*32+s[1]);if(g!=null&&g.formula)o.add(g);}for(const q of f.rects)for(const g of v)if(g.c>=q[1]&&g.c<=q[3]&&g.r>=q[2]&&g.r<=q[4])o.add(g);f.deps=o;}const z=new Set(),u=new Map(),k=[];const j=f=>{u.set(f,1);k.push(f);for(const y of f.deps){if(u.get(y)===1){for(let i=k.indexOf(y);i<k.length;i++)z.add(k[i]);}else if(!u.has(y))j(y);}k.pop();u.set(f,2);};for(const f of v)if(!u.has(f))j(f);const G=(c,r)=>{const x=w.get(r*32+c);if(x==null)return null;if(!x.formula)return x.value;if(z.has(x))return C;if(x.value==null){try{x.value=ev(x.ast)??0;}catch(e){x.value=e;}}return x.value;};
const K=n=>n[0]=="g"?n.slice(1):n[0]=="r"?[n[1],n[2],n[1],n[2]]:null;
const S=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(G(c,r));return o;};
const M=a=>{const o=[];for(const x of a){const q=K(x);if(q!==null){for(const v of S(q)){if(E(v))throw v;if(typeof v=="number")o.push(v);}}else o.push(N(ev(x)));}return o;};
const H=(v,list,t)=>{let f=-1;for(let i=0;i<list.length;i++){const x=list[i];if(x==null||v==null||E(x)||E(v)||L(x)!==L(v))continue;const o=J(x,v);if(t===0){if(o===0)return i;}else if(t===1?o<=0:o>=0)f=i;else break;}return f;};
const W=a=>Math.trunc(N(ev(a)));
const ex=(a,hi)=>{const xs=M(a);let m=xs.length===0?0:xs[0];for(const x of xs)if(hi?x>m:x<m)m=x;return m;};
function sd(a,left){const t=T(ev(a[0])),n=a.length===2?W(a[1]):1;if(n<0)throw V;return left?t.slice(0,n):n===0?"":t.slice(-n);}
function pt(a,k){const n=Math.floor(N(ev(a[0])));if(n<61||n>2958465)throw U;const dt=new Date(EP+n*86400000);return[dt.getUTCFullYear(),dt.getUTCMonth()+1,dt.getUTCDate()][k];}
const CMP={"=":o=>o===0,"<>":o=>o!==0,"<":o=>o<0,">":o=>o>0,"<=":o=>o<=0,">=":o=>o>=0};
const F={
SUM:a=>fn(M(a).reduce((s,x)=>s+x,0)),
AVERAGE:a=>{const xs=M(a);if(xs.length===0)throw D;return fn(xs.reduce((s,x)=>s+x,0)/xs.length);},
MIN:a=>ex(a,0),
MAX:a=>ex(a,1),
COUNT:a=>{let n=0;for(const x of a){const q=K(x);if(q!==null){for(const v of S(q))if(typeof v=="number")n++;continue;}try{const v=ev(x);if(typeof v=="number"||typeof v=="boolean")n++;else if(typeof v=="string"){N(v);n++;}}catch(e){}}return n;},
IF:a=>{if(B(ev(a[0])))return ev(a[1]);return a.length===3?ev(a[2]):!1;},
VLOOKUP:a=>{const v=ev(a[0]);if(E(v))throw v;if(v==null)throw A;const q=K(a[1]);if(q==null)throw V;const p=W(a[2]),h=a.length===4?B(ev(a[3])):!0;if(p<1)throw V;if(p>q[2]-q[0]+1)throw R;const k=H(v,S([q[0],q[1],q[0],q[3]]),h?1:0);if(k<0)throw A;return G(q[0]+p-1,q[1]+k);},
INDEX:a=>{const q=K(a[0]);if(q==null)throw V;let w=W(a[1]),p=1;if(a.length===3)p=W(a[2]);else if(q[1]===q[3]&&q[2]>q[0]){p=w;w=1;}if(w<1||p<1)throw V;if(w>q[3]-q[1]+1||p>q[2]-q[0]+1)throw R;return G(q[0]+p-1,q[1]+w-1);},
MATCH:a=>{const v=ev(a[0]);if(E(v))throw v;if(v==null)throw A;const q=K(a[1]);if(q==null)throw V;let t=1;if(a.length===3)t=Math.sign(W(a[2]));if(q[1]!==q[3]&&q[0]!==q[2])throw A;const k=H(v,S(q),t);if(k<0)throw A;return k+1;},
CONCAT:a=>{let s="";for(const x of a){const q=K(x);for(const v of q!==null?S(q):[ev(x)])s+=T(v);}return s;},
LEFT:a=>sd(a,!0),
RIGHT:a=>sd(a,!1),
LEN:a=>T(ev(a[0])).length,
DATE:a=>{const[y,m,d]=a.map(W);if(y<1900||y>9999)throw U;const s=Math.round((Date.UTC(y,m-1,d)-EP)/86400000);if(!(s>=61&&s<=2958465))throw U;return s;},
YEAR:a=>pt(a,0),
MONTH:a=>pt(a,1),
DAY:a=>pt(a,2)};
function X(op,a,b){if(op=="&")return T(a)+T(b);if(CMP[op]!=null)return CMP[op](J(a,b));const x=N(a),y=N(b);if(op=="+")return fn(x+y);if(op=="-")return fn(x-y);if(op=="*")return fn(x*y);if(op=="/"){if(y===0)throw D;return fn(x/y);}if(x===0&&y===0)throw U;if(x===0&&y<0)throw D;const p=Math.pow(x,y);if(Number.isNaN(p))throw U;return fn(p);}
function ev(n){const k=n[0];if(k=="l")return n[1];if(k=="r")return G(n[1],n[2]);if(k=="g")throw V;if(k=="m")throw Q;if(k=="n"){const v=ev(n[2]);if(n[1]=="+")return v;const x=N(v);return x===0?0:-x;}if(k=="p")return N(ev(n[1]))/100;if(k=="f"){if(!Object.hasOwn(F,n[1]))throw Q;return F[n[1]](n[2]);}return X(n[1],ev(n[2]),ev(n[3]));}
return v.map(f=>{const x=G(f.c,f.r),t=E(x)?x.e:typeof x=="boolean"?(x?"TRUE":"FALSE"):typeof x=="string"?JSON.stringify(x):x===null?"0":x;return`${f.ref}\t${t}\n`;}).join("");}
for(const id of readdirSync(I)){mkdirSync(O+"/"+id,{recursive:!0});writeFileSync(O+"/"+id+"/values.txt",Y(readFileSync(I+"/"+id+"/workbook.txt","utf8")));}
