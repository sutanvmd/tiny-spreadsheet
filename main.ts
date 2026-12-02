import*as fs from 'node:fs';
const E=(c)=>({e:c}),X=(v)=>typeof v?.e=='string';
const [DV,VL,RF,NM,NA,NU,CI]='#DIV/0!|#VALUE!|#REF!|#NAME?|#N/A|#NUM!|#CIRC!'.split('|');
const CO=(s)=>({c:s.charCodeAt(0)-64,r:+s.slice(1)}),KY=(s)=>(+s.slice(1))*32+s.charCodeAt(0)-64;
const RE=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
function tk(s){const o=[];let m;while((m=RE.exec(s))){const g=m.findIndex((v,j)=>j>0&&v!=null)-1,v=m[g+1];o.push([g,g==0?+v:g==1?v.slice(1,-1).replaceAll('""','"'):g==2?v.replaceAll('$',''):g==3?v.toUpperCase():v]);}return o;}
const PR={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5};
function ps(s,dk){
const t=tk(s);let i=0;
const op=(v)=>t[i]&&t[i][0]==4&&t[i][1]==v;
function ex(m){let a=pr();while(t[i]&&PR[t[i][1]]>=m){const o=t[i++][1];a=[7,o,a,ex(PR[o]+1)];}return a;}
function pr(){
let a;const x=t[i++];
if(x[0]<2)a=[0,x[1]];
else if(x[0]==2){
const [p,q]=x[1].split(':'),f=CO(p),g=!q?f:CO(q),l=f.c<g.c?f.c:g.c,u=f.r<g.r?f.r:g.r,r=f.c>g.c?f.c:g.c,d=f.r>g.r?f.r:g.r;
for(let rr=u;rr<=d;rr++)for(let cc=l;cc<=r;cc++)dk.push(rr*32+cc);
a=[!q?1:2,l,u,r,d];
}
else if(x[0]==3){
if(op('(')){i++;const g=[];if(!op(')')){g.push(ex(1));while(op(',')){i++;g.push(ex(1));}}i++;a=[6,x[1],g];}
else a=x[1]=='TRUE'?[0,true]:x[1]=='FALSE'?[0,false]:[3];
}
else if(x[0]==4&&(x[1]=='-'||x[1]=='+'))a=[4,x[1],pr()];
else {a=ex(1);i++;}
while(op('%')){i++;a=[5,a];}
return a;
}
return ex(1);
}
const EP=-25569;
function SH(cells){
const at={},circ={},fk=[];
for(const [rf,ct]of cells){
const k=KY(rf);
if(ct[0]=='='){const dk=[];at[k]={a:ps(ct.slice(1),dk),d:dk};fk.push(k);}
else at[k]={v:ct[0]=="'"?ct.slice(1):ct=='TRUE'?true:ct=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(ct)?+ct:ct};
}
for(const k of fk){const s=new Set(),w=[...at[k].d];while(w.length){const u=w.pop();if(u==k){circ[k]=1;break;}const g=at[u];if(!g||!g.a||s.has(u))continue;s.add(u);w.push(...g.d);}}
const fin=(x)=>Number.isFinite(x)?x:E(NU);
function cv(k){const x=at[k];if(!x)return null;if(!x.a)return x.v;if(circ[k])return E(CI);if(x.v==null){const v=ev(x.a);x.v=v==null?0:v;}return x.v;}
const NT=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
function N(v){if(typeof v!='string')return typeof v=='number'?v:v==null?0:X(v)?v:v?1:0;const m=NT.exec(v);return !m?E(VL):m[2]=='%'?+m[1]/100:+m[1];}
function T(v){return typeof v=='string'?v:v==null?'':X(v)?v:typeof v=='boolean'?(v?'TRUE':'FALSE'):v==0?'0':String(+v.toPrecision(15));}
function B(v){return typeof v=='boolean'?v:X(v)?v:v==null?false:typeof v=='number'?v!=0:v.toUpperCase()=='TRUE'?true:v.toUpperCase()=='FALSE'?false:E(VL);}
const R=(v)=>typeof v=='number'?0:typeof v=='string'?1:2;
function D(a,b){
const sb=(v,o)=>v==null?(typeof o=='number'?0:typeof o=='string'?'':false):v;
if(a==null||b==null){if(a==null&&b==null)return 0;a=sb(a,b);b=sb(b,a);}
const r=R(a),s=R(b);
if(r!=s)return r<s?-1:1;
if(r==1){a=a.toLowerCase();b=b.toLowerCase();}
return a<b?-1:a>b?1:0;
}
const Q=(n)=>n[0]>0&&n[0]<3?n:null;
function C(q){const o=[];for(let r=q[2];r<=q[4];r++)for(let c=q[1];c<=q[3];c++)o.push(cv(r*32+c));return o;}
function L(v,list,t){let f=-1;const rv=R(v);for(let k=0;k<list.length;k++){const x=list[k];if(x==null||X(x)||R(x)!=rv)continue;const o=D(x,v);if(t==0){if(o==0)return k;}else if(t==1?o<=0:o>=0)f=k;else break;}return f;}
const ck=(a,lo,hi)=>{if(a.length<lo||a.length>hi)throw E(VL);};
const iw=(x)=>{const n=N(ev(x));if(X(n))throw n;return Math.trunc(n);};
const pick=(q,r,c)=>r<1||c<1?E(VL):r>q[4]-q[2]+1||c>q[3]-q[1]+1?E(RF):cv((q[2]+r-1)*32+q[1]+c-1);
const H=(a,mode)=>{let s=0,mn=1/0,mx=-1/0,n2=0;const ac=(v)=>{s+=v;if(v<mn)mn=v;if(v>mx)mx=v;n2++;};for(const x of a){const q=Q(x);if(q!=null){for(const v of C(q)){if(X(v))return v;if(typeof v=='number')ac(v);}}else{const v=N(ev(x));if(X(v))return v;ac(v);}}return mode==0?fin(s):mode==1?(n2==0?E(DV):fin(s/n2)):n2==0?0:mode==2?mn:mx;};
const Y=(a,l)=>{ck(a,1,2);const t=T(ev(a[0]));if(X(t))return t;const n=a.length==2?iw(a[1]):1;if(n<0)return E(VL);return l?t.slice(0,n):n==0?'':t.slice(-n);};
const P=(a,k)=>{ck(a,1,1);let n=N(ev(a[0]));if(X(n))return n;n=Math.floor(n);if(n<61||n>2958465)return E(NU);const d=new Date((n+EP)*864e5);return k==0?d.getUTCFullYear():k==1?d.getUTCMonth()+1:d.getUTCDate()};;
const lk=(a)=>{const v=ev(a[0]);if(X(v))return v;if(v==null)return E(NA);const q=Q(a[1]);return !q?E(VL):[v,q];};
const F={
SUM:(a)=>H(a,0),AVERAGE:(a)=>H(a,1),MIN:(a)=>H(a,2),MAX:(a)=>H(a,3),
COUNT:(a)=>{let n=0;for(const x of a){const q=Q(x);if(q!=null){for(const v of C(q))if(typeof v=='number')n++;continue;}const v=ev(x),t=typeof v;if(t=='number'||t=='boolean'||(t=='string'&&!X(N(v))))n++;}return n;},
IF:(a)=>{ck(a,2,3);const c=B(ev(a[0]));if(X(c))return c;return c?ev(a[1]):a.length==3?ev(a[2]):false;},
VLOOKUP:(a)=>{ck(a,3,4);const z=lk(a);if(X(z))return z;const v=z[0],q=z[1];const c=iw(a[2]);const p=a.length==4?B(ev(a[3])):true;if(X(p))return p;if(c<1)return E(VL);if(c>q[3]-q[1]+1)return E(RF);const k=L(v,C([2,q[1],q[2],q[1],q[4]]),p?1:0);return k<0?E(NA):pick(q,k+1,c);},
INDEX:(a)=>{ck(a,2,3);const q=Q(a[0]);if(!q)return E(VL);let r=iw(a[1]),c=1;if(a.length==3)c=iw(a[2]);else if(q[2]==q[4]&&q[3]>q[1]){c=r;r=1;}return pick(q,r,c);},
MATCH:(a)=>{ck(a,2,3);const z=lk(a);if(X(z))return z;const v=z[0],q=z[1];let t=1;if(a.length==3)t=Math.sign(iw(a[2]));if(q[2]!=q[4]&&q[1]!=q[3])return E(NA);const k=L(v,C(q),t);return k<0?E(NA):k+1;},
CONCAT:(a)=>{let s='';for(const x of a){const q=Q(x);for(const v of q!=null?C(q):[ev(x)]){const t=T(v);if(X(t))return t;s+=t;}}return s;},
LEFT:(a)=>Y(a,true),RIGHT:(a)=>Y(a,false),
LEN:(a)=>{ck(a,1,1);const t=T(ev(a[0]));return X(t)?t:t.length;},
DATE:(a)=>{ck(a,3,3);const p=a.map(iw);if(p[0]<1900||p[0]>9999)return E(NU);const mo=p[0]*12+(p[1]-1),yy=Math.floor(mo/12),s=Date.UTC(yy,mo-yy*12,1)/864e5+(p[2]-1)-EP;return s<61||s>2958465?E(NU):s;},
YEAR:(a)=>P(a,0),MONTH:(a)=>P(a,1),DAY:(a)=>P(a,2),
};
function ev(n){
switch(n[0]){
case 0:return n[1];
case 1:return cv(n[2]*32+n[1]);
case 2:case 3:return E(n[0]==2?VL:NM);
case 4:case 5:{const w=ev(n[n[0]==4?2:1]);if(n[0]==4&&n[1]=='+')return w;const x=N(w);return X(x)?x:n[0]==5?x/100:x==0?0:-x;}
case 6:{if(!Object.hasOwn(F,n[1]))return E(NM);try{return F[n[1]](n[2]);}catch(e){if(!X(e))throw e;return e;}}
case 7:{
const op=n[1],a=ev(n[2]),b=ev(n[3]);
if(op=='&'){const s=T(a);if(X(s))return s;const t=T(b);return X(t)?t:s+t;}
if(PR[op]==1){if(X(a))return a;if(X(b))return b;const o=D(a,b);return op=='='?o==0:op=='<>'?o!=0:op=='<'?o<0:op=='>'?o>0:op=='<='?o<=0:o>=0;}
const x=N(a);if(X(x))return x;
const y=N(b);if(X(y))return y;
if(op=='/')return y==0?E(DV):fin(x/y);
if(op=='^'){if(x==0)return y==0?E(NU):y<0?E(DV):0;return fin(Math.pow(x,y));}
return fin(op=='+'?x+y:op=='-'?x-y:x*y);
}
}
}
return ref=>cv(KY(ref));
}
const fmt=(v)=>X(v)?v.e:typeof v=='boolean'?(v?'TRUE':'FALSE'):typeof v=='string'?JSON.stringify(v):v==null?'0':String(v);
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const id of fs.readdirSync(I)){
const cells=fs.readFileSync(I+'/'+id+'/workbook.txt','utf8').split('\n').filter((l)=>l).map((l)=>l.split('\t'));
const vo=SH(cells);
fs.mkdirSync(O+'/'+id,{recursive:true});
let out='';
for(const x of cells)if(x[1][0]=='=')out+=x[0]+'\t'+fmt(vo(x[0]))+'\n';
fs.writeFileSync(O+'/'+id+'/values.txt',out);
}
