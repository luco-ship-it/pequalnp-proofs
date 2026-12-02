import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127874__k14
open PEqualNP.CircuitLowerBounds
section
open List
abbrev B:=Bool
abbrev L:=List
abbrev LN:=L Nat
abbrev N3:=Nat×Nat×Nat
abbrev N4:=Nat×Nat×Nat×Nat
abbrev a3:=BitVec 64
abbrev a4:=Fin 64
abbrev G3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)
abbrev F2 (g:Gate):Prop:=G3 g/\g.inputs.length<=2
def a5:a3:=0
def a6:a3:=BitVec.allOnes 64
def a7 (a:a3):a3:= ~~~a
def a8 (d:Nat) (a b:a3):a3:=if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&& ~~~b else ~~~a&&&b
def a9 (a:a3):Prop:=a≠a5/\a≠a6
def b1 (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
def b2 {t} (s:B) (x:t) (l:L t):L t:=if s then x::l else l
theorem be {a b}:Nat.beq a b=true->a=b:=Nat.eq_of_beq_eq_true
theorem bf:(false=true)=False:=by decide
theorem ba {a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
theorem bo {a b}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
theorem bn {a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
theorem bl {a b}:(Nat.blt a b=true)=(a<b):=Nat.blt_eq
theorem bz (i):(0:Nat).testBit i=false:=Nat.zero_testBit i
theorem gd {t} (l:L t) (i:Nat) (d:t):l.getD i d=l[i]?.getD d:=getD_eq_getElem?_getD
theorem eqb {a b:Nat} (h:∀ i,a.testBit i=b.testBit i):a=b:=Nat.eq_of_testBit_eq h
theorem mc {t} {a b:t} {l:L t}:a ∈ b::l↔a=b\/a ∈ l:=mem_cons
theorem mm {t u} {f:t->u} {l:L t} {b:u}:b ∈ l.map f↔∃ a ∈ l,f a=b:=mem_map
theorem ms {t} {a b:t}:a ∈ [b]↔a=b:=mem_singleton
theorem ma {t} {a:t} {s r:L t}:a ∈ s++r↔a ∈ s\/a ∈ r:=mem_append
theorem nc {t} {a:t} {l:L t}:(a::l).Nodup↔a ∉ l/\l.Nodup:=nodup_cons
theorem ae {t} {p:t->B} {l:L t}:l.all p=true↔∀ x ∈ l,p x=true:=all_eq_true
theorem an {t} {p:t->B} {l:L t}:l.any p=true↔∃ x ∈ l,p x=true:=any_eq_true
theorem m3m {t u} {f:t->u} {a:t} {l:L t} (h:a ∈ l):f a ∈ l.map f:=mem_map_of_mem h
theorem lc {t} (a:t) (l:L t):(a::l).length=l.length+1:=rfl
theorem mp {t u} (f:t->u) (a:t) (l:L t):(a::l).map f=f a::l.map f:=rfl
theorem bct {t} (a b:t):(bif true then a else b)=a:=rfl
theorem bcf {t} (a b:t):(bif false then a else b)=b:=rfl
theorem bta (a:B):(true&&a)=a:=Bool.true_and a
theorem bfa (a:B):(false&&a)=false:=Bool.false_and a
theorem bat (a:B):(a&&true)=a:=Bool.and_true a
theorem baf (a:B):(a&&false)=false:=Bool.and_false a
theorem bfo (a:B):(false||a)=a:=Bool.false_or a
theorem bof (a:B):(a||false)=a:=Bool.or_false a
theorem bnt:(!true)=false:=rfl
theorem bnf:(!false)=true:=rfl
theorem m2o (n:Nat):n%2=0\/n%2=1:=Nat.mod_two_eq_zero_or_one n
theorem pl {a b:Nat} (h:a<=b):2^a<=2^b:=Nat.pow_le_pow_right (by decide) h
theorem dt:decide True=true:=rfl
theorem df:decide False=false:=rfl
theorem it_ {t} (a b:t):(if True then a else b)=a:=ite_true a b
theorem if_ {t} (a b:t):(if False then a else b)=b:=ite_false a b
theorem cm {t} [BEq t] [LawfulBEq t] {l:L t} {a:t}:l.contains a=decide (a ∈ l):=by simp only [contains_eq_mem]
theorem bq {t} [BEq t] [LawfulBEq t] {a b:t}:(a==b)=true↔a=b:=beq_iff_eq
theorem a0s {s t:LN} (p:s.Perm t):s.sum=t.sum:=by
 induction p with | nil=>rfl | cons _ _ h=>simp only [sum_cons,h] | swap=>simp only [sum_cons];omega | trans _ _ a b=>exact a.trans b
theorem a0l {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->(∀ x ∈ s,x ∈ r)->s.length<=r.length
 | [],_,_,_=>Nat.zero_le _
 | x::_,r,d,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have h1:=(perm_cons_erase (u x (.head _))).length_eq
  have h2:=a0l nx fun y h=>(mem_erase_of_ne fun e:y=x=>hx (e▸h)).mpr (u y (.tail _ h));simp only [lc] at h1 ⊢;omega
theorem a0 {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->s.length=r.length->(∀ x ∈ s,x ∈ r)->s.Perm r
 | [],[],_,_,_=>.nil
 | [],_::_,_,h,_=>by cases h
 | x::_,r,d,l,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have p:=(perm_cons_erase (u x (.head _))).symm;have h:=p.length_eq
  exact (Perm.cons x (a0 nx (by simp only [lc] at l h;omega) fun y hy=>(mem_erase_of_ne fun e:y=x=>hx (e▸hy)).mpr (u y (.tail _ hy)))).trans p
theorem a2 {t u} {f:t->u}:∀ {l:L t},l.Nodup->(∀ x ∈ l,∀ y ∈ l,f x=f y->x=y)->(l.map f).Nodup
 | [],_,_=>.nil
 | x::_,d,j=>by
  obtain ⟨hx,nx⟩:=nc.mp d
  exact nc.mpr ⟨fun m=>by obtain ⟨y,h,e⟩:=mm.mp m;exact hx (j y (.tail _ h) x (.head _) e▸h),a2 nx fun a ha b hb=>j a (.tail _ ha) b (.tail _ hb)⟩
theorem a1 {t} [BEq t] [LawfulBEq t] {U:L t} {a b:t} (d:U.Nodup) (e:a≠b):
  let r:=(U.erase a).erase b
  (b2 (U.contains a) a (b2 (U.contains b) b r)).Perm U/\a ∉ r/\b ∉ r/\r.Nodup:=by
 intro r
 have pe:∀ (V:L t) (x:t),(b2 (V.contains x) x (V.erase x)).Perm V:=fun V x=>by
  cases h:V.contains x
  · rw [show b2 false x (V.erase x)=V.erase x from rfl,erase_of_not_mem (by simp only [cm,decide_eq_false_iff_not] at h;exact h)]
  · exact (perm_cons_erase (by simp only [cm,decide_eq_true_eq] at h;exact h)).symm
 have p:(b2 (U.contains b) b r).Perm (U.erase a):=(show U.contains b=(U.erase a).contains b by simp only [cm,mem_erase_of_ne e.symm])▸pe (U.erase a) b
 exact ⟨(by cases U.contains a;exact p;exact .cons a p:(b2 _ a _).Perm _).trans (pe U a),fun h=>d.not_mem_erase (mem_of_mem_erase h),(d.erase a).not_mem_erase,(d.erase a).erase b⟩
theorem b4 {d:Nat} (h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem b5 {d:Nat} (h:d<4) (a b:a3):a8 d a b=a8 (b1 d) b a:=by rcases b4 h with rfl | rfl | rfl | rfl<;>simp only [a8,b1,Nat.reduceEqDiff,if_,it_,BitVec.and_comm,BitVec.or_comm]
def b3 (T:a3):Nat->L a3->Prop
 | 0,S=>S.Perm [T]/\a9 T
 | k+1,S=>∃ (a b:a3) (r:L a3) (d:Nat) (ja jb:B),d<4/\(a::b::r).Perm S/\a9 a/\a9 b/\a≠b/\a8 d a b ∉ S/\a ∉ r/\b ∉ r/\r.Nodup/\b3 T k (a8 d a b::b2 ja a (b2 jb b r))
theorem b7 {T k S S'} (p:S.Perm S') (h:b3 T k S):b3 T k S':=by
 cases k with | zero=>exact ⟨p.symm.trans h.1,h.2⟩ | succ=>obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,f,x,y,n,tl⟩:=h;exact ⟨a,b,r,d,u,v,hd,hp.trans p,ha,hb,e,fun m=>f (p.mem_iff.mpr m),x,y,n,tl⟩
theorem b8 {T k S} (h:b3 T k S):S.Nodup:=by
 cases k with | zero=>exact h.1.nodup_iff.mpr (nc.mpr ⟨not_mem_nil,.nil⟩) | succ=>obtain ⟨_,_,_,_,_,_,_,p,_,_,e,_,x,y,n,_⟩:=h;exact p.nodup_iff.mp (nc.mpr ⟨fun m=>(mc.mp m).elim e x,nc.mpr ⟨y,n⟩⟩)
theorem h6 {t} {k:B} {x a:t} {xs} (h:x ∈ b2 k a xs):x=a\/x ∈ xs:=by cases k;exact .inr h;exact mc.mp h
theorem b9 {T k S} (h:b3 T k S):∀ x ∈ S,a9 x:=by
 induction k generalizing S with
 | zero=>intro x hx;rw [ms.mp (h.1.mem_iff.mp hx)];exact h.2
 | succ _ ih=>
  obtain ⟨_,_,_,_,u,v,_,p,ha,hb,_,_,_,_,_,tl⟩:=h;intro x hx
  rcases mc.mp (p.mem_iff.mpr hx) with rfl | hx;exact ha;rcases mc.mp hx with rfl | hx;exact hb
  exact ih tl x (.tail _ (by cases u<;>cases v<;>first | exact hx | exact .tail _ hx | exact .tail _ (.tail _ hx)))
theorem c0 {T k S} (h:b3 T k S):S.length<=k+1:=by
 induction k generalizing S with
 | zero=>rw [h.1.length_eq];exact Nat.le_refl 1
 | succ _ ih=>obtain ⟨_,_,_,_,u,v,_,p,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;have h2:=p.length_eq;cases u<;>cases v<;>simp only [b2,bf,if_,it_,lc] at h1 h2 ⊢<;>omega
def c1 (i:a4) (a:a3):B:=a.getLsbD i.val
theorem c2 (i):c1 i a5=false:=bz _
theorem c3 (i):c1 i a6=true:=by simp only [c1,a6,BitVec.getLsbD_allOnes,i.isLt,dt]
theorem c4 (i) (a:a3):c1 i (a7 a)= !(c1 i a):=by simp only [c1,a7,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c5 (i d) (a b:a3):c1 i (a8 d a b)=(if d=0 then c1 i a&&c1 i b else if d=1 then c1 i a||c1 i b else if d=2 then c1 i a&& !(c1 i b) else !(c1 i a)&&c1 i b):=by
 unfold a8;split;exact BitVec.getLsbD_and ..;split;exact BitVec.getLsbD_or ..;split<;>simp only [c1,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c6 {a b:a3} (h:∀ i,c1 i a=c1 i b):a=b:=BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def c7 (a:a3):a3:=if c1 0 a then a7 a else a
theorem d1 (a:a3):c7 (a7 a)=c7 a:=by cases h:c1 0 a<;>simp only [c7,c4,h,bnf,bnt,bf,it_,if_];exact BitVec.not_not
def d4 (d:B) (a b:a3):=if d then a|||b else a&&&b
theorem d5 (i) (d:B) (a b:a3):c1 i (d4 d a b)=(if d then c1 i a||c1 i b else c1 i a&&c1 i b):=by cases d;exact BitVec.getLsbD_and ..;exact BitVec.getLsbD_or ..
def d7 (w:L a3) (g:Gate):a3:=let xs:=g.inputs.map (w.getD · a5);match g.op with | .and=>xs.foldr (d4 false) a6 | .or=>xs.foldr (d4 true) a5 | .not=>a7 (xs.headD a5) | _=>a5
def d8:L Gate->L a3->L a3 | [],w=>w | g::gs,w=>d8 gs (w++[d7 w g])
def d9 (w:L a3) (v:a3):Prop:=v ∈ w\/¬a9 v
def e0 (w:L a3) (v:a3):Prop:=d9 w (c7 v)
def e1 (w:L a3) (z:a3):Prop:=∃ d a b,d<4/\a ∈ w/\b ∈ w/\a9 a/\a9 b/\a≠b/\z=a8 d a b
theorem e5 {w a b} (d:B) (ha:e0 w a) (hb:e0 w b):e0 w (d4 d a b)\/e1 w (c7 (d4 d a b)):=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\c7 (d4 d a b)=a8 e (c7 a) (c7 b):=⟨if d then (if c1 0 a then (if c1 0 b then 0 else 2) else (if c1 0 b then 3 else 1)) else (if c1 0 a then (if c1 0 b then 1 else 3) else (if c1 0 b then 2 else 0)),by cases d<;>cases c1 0 a<;>cases c1 0 b<;>decide,c6 fun i=>by cases d<;>cases h1:c1 0 a<;>cases h2:c1 0 b<;>simp only [c7,d5,h1,h2,c5,c4,bat,baf,bof,Bool.or_true,bf,it_,if_]<;>cases c1 i a<;>cases c1 i b<;>rfl⟩
 unfold e0 at ha hb ⊢;rw [eq]
 have n1:∀ x,c7 x≠a6:=fun x h=>by have h0:c1 0 (c7 x)=false:=(by cases h1:c1 0 x<;>simp only [c7,h1,bf,if_,it_,c4,bnt]);rw [h,c3] at h0;cases h0
 have x1:=n1 a;have y1:=n1 b;generalize c7 a=x at ha x1 ⊢;generalize c7 b=y at hb y1 ⊢
 have rz:d9 w a5:=.inr (·.1 rfl)
 have mk:∀ z,(∀ i,c1 i (a8 e x y)=c1 i z)->d9 w z->d9 w (a8 e x y):=fun z h u=>(c6 h).symm▸u
 by_cases h:x=y
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk x (fun i=>?_) ha;rw [c5];cases c1 i x<;>decide) | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide)
 by_cases x0:x=a5
 · subst x;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i y<;>decide) | (refine mk y (fun i=>?_) hb;rw [c5,c2];cases c1 i y<;>decide)
 by_cases y0:y=a5
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide) | (refine mk x (fun i=>?_) ha;rw [c5,c2];cases c1 i x<;>decide)
 exact .inr ⟨e,x,y,he,ha.resolve_right (· ⟨x0,x1⟩),hb.resolve_right (· ⟨y0,y1⟩),⟨x0,x1⟩,⟨y0,y1⟩,h,rfl⟩
theorem e6 {w} {v:a3} (h:v=a5\/v=a6):e0 w v:=.inr fun p=>by rcases h with rfl | rfl<;>exact p.1 (by decide)
def e8 (g:Gate):B:=match g.op with | .not=>true | _=>false
theorem f0 {T} {w:L a3} {z:a3} {k S c} (h:b3 T k S) (hz:d9 w z\/(c=1/\e1 w z)) (u:∀ a ∈ S,a ∈ w++[z]):∃ k' S',k'<=k+c/\b3 T k' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases m:z ∈ S
 · by_cases hw:z ∈ w
   · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).elim id (ms.mp ·▸hw)⟩
   · rcases hz with r | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,e,rfl⟩
     · exact False.elim ((r.resolve_left hw) (b9 h z m))
     · let U:=S.erase (a8 d a b);have n:=b8 h
       have hU:∀ v ∈ U,v ∈ w:=fun v hv=>(ma.mp (u v (mem_of_mem_erase hv))).resolve_right fun q=>n.not_mem_erase (ms.mp q▸hv)
       obtain ⟨p1,r1,r2,nr⟩:=a1 (n.erase _) e
       have rw':∀ v ∈ (U.erase a).erase b,v ∈ w:=fun v hv=>hU v (mem_of_mem_erase (mem_of_mem_erase hv))
       exact ⟨k+1,a::b::_,Nat.le_refl _,⟨a,b,_,d,_,_,hd,.refl _,pa,pb,e,fun q=>by rcases mc.mp q with j | q;exact hw (j.symm▸ha);rcases mc.mp q with j | q;exact hw (j.symm▸hb);exact hw (rw' _ q),r1,r2,nr,b7 ((perm_cons_erase m).trans (.cons _ p1.symm)) h⟩,fun v hv=>by rcases mc.mp hv with rfl | hv;exact ha;rcases mc.mp hv with rfl | hv;exact hb;exact rw' v hv⟩
 · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).resolve_right fun q=>m (ms.mp q▸ha)⟩
theorem f2 (i) (w:L a3) (j:Nat):(w.map (c1 i)).getD j false=c1 i (w.getD j a5):=by rw [gd,gd,getElem?_map];cases w[j]? with | none=>exact (c2 _).symm | some _=>rfl
theorem f4 (gs:L Gate) (i) (w:L a3) (hg:∀ g ∈ gs,G3 g):
  (d8 gs w).map (c1 i)=gs.foldl (fun (l:L B) g=>l++[g.op.eval (g.inputs.map (l.getD · false))]) (w.map (c1 i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  have rb:c1 i (d7 w g)=g.op.eval (g.inputs.map ((w.map (c1 i)).getD · false)):=by
   obtain ⟨o,l⟩:=g;have h:=hg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at h;simp only [d7,f2]
   rcases h with rfl | rfl | rfl
   · clear ih hg;induction l with | nil=>exact c3 _ | cons a l h=>change c1 i (d4 false _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)&&·) h
   · clear ih hg;induction l with | nil=>exact c2 _ | cons a l h=>change c1 i (d4 true _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)||·) h
   · cases l with | nil=>change c1 i (a7 a5)= !false;rw [c4,c2] | cons=>exact c4 _ _
  change (d8 gs (w++[d7 w g])).map _ =_;rw [ih _ fun a ha=>hg a (.tail _ ha)];simp only [foldl_cons,map_append,map_singleton,rb]
abbrev f5 (R:Type):=R->B
def f6 {R} (a:f5 R):f5 R:=(!a ·)
def f7 {R} (o:B) (a b:f5 R):f5 R:=if o then fun r=>a r||b r else fun r=>a r&&b r
def f8 {R} (d:Nat) (a b:f5 R):f5 R:=if d=0 then f7 false a b else if d=1 then f7 true a b else if d=2 then f7 false a (f6 b) else f7 false (f6 a) b
def f9 {R} (a:f5 R):Prop:=∃ b:B,a=fun _=>b
noncomputable def g0 {R} (a:f5 R):Nat:=@ite _ (f9 a) (Classical.propDecidable _) 1 0
noncomputable def g1 {R} (xs:L (f5 R)):Nat:=(xs.map g0).sum
def g2 {R} (p:L (f5 R)) (v:f5 R):Prop:=v ∈ p\/f9 v\/f6 v ∈ p
def g4 {R} (r:L (f5 R)):Nat->L (f5 R)->Prop
 | 0,b=>b=r
 | p+1,c=>∃ (o:B) (bk:L (f5 R)) (a b:f5 R),g4 r p bk/\g2 bk a/\g2 bk b/\c=f7 o a b::bk
def g5 {R} (g:f5 R):Nat->L (f5 R)->Prop
 | 0,z=>Perm [g] z
 | s+1,z=>∃ (o:Nat) (u v:B) (a b:f5 R) (r:L (f5 R)),o<4/\(a::b::r).Perm z/\g5 g s (f8 o a b::b2 u a (b2 v b r))
theorem g9 {R} (a:f5 R):f6 (f6 a)=a:=funext fun r=>Bool.not_not (a r)
theorem h1 {R} {bk:L (f5 R)} {a} (h:g2 bk a):g2 bk (f6 a):=by rcases h with h | ⟨v,rfl⟩ | h;exact .inr (.inr ((g9 a).symm▸h));exact .inr (.inl ⟨!v,rfl⟩);exact .inl h
theorem h3 {R} {bk v} (w:f5 R) (h:g2 bk v):g2 (w::bk) v:=h.imp (.tail _) (Or.imp id (.tail _))
theorem h5 {R} {bk:L (f5 R)} {d a b} (hd:d<4) (ha:g2 bk a) (hb:g2 bk b):∃ o x y,f8 d a b=f7 o x y/\g2 bk x/\g2 bk y/\g0 x=g0 a/\g0 y=g0 b:=by
 have ci:∀ z:f5 R,g0 (f6 z)=g0 z:=fun z=>by
  have e:f9 (f6 z)↔f9 z:=⟨fun ⟨v,hv⟩=>⟨!v,g9 z▸congrArg f6 hv⟩,fun ⟨v,hv⟩=>⟨!v,hv▸rfl⟩⟩
  unfold g0;by_cases h:f9 z;simp only [h,e.mpr h,it_];simp only [h,show ¬f9 (f6 z) from (h <| e.mp ·),if_]
 rcases b4 hd with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,f6 b,rfl,ha,h1 hb,rfl,ci b⟩
 · exact ⟨false,f6 a,b,rfl,h1 ha,hb,ci a,rfl⟩
theorem h7 {R} {g:f5 R} (c:¬f9 g) {s ws} (h:g5 g s ws) (rt:L (f5 R)) {p bk} (hp:g4 rt p bk) (hs:∀ a ∈ ws,g2 bk a):
  ∃ q n,g4 rt q n/\g2 n g/\q+g1 ws<=p+s:=by
 induction s generalizing ws p bk with
 | zero=>refine ⟨p,bk,hp,hs g (h.mem_iff.mp (.head _)),?_⟩;unfold g1;rw [a0s (h.symm.map g0)];simp only [mp,map_nil,sum_cons,sum_nil,g0,c,if_];omega
 | succ s ih=>
  obtain ⟨op,u,v,a,b,r,hd,pm,tl⟩:=h
  have s':∀ w ∈ a::b::r,g2 bk w:=fun w hw=>hs w (pm.mem_iff.mp hw)
  obtain ⟨o,x,y,eq,hx,hy,cx,cy⟩:=h5 hd (s' a (.head _)) (s' b (.tail _ (.head _)))
  have ext:∃ q0 b0,g4 rt q0 b0/\g2 b0 (f7 o x y)/\(∀ w,g2 bk w->g2 b0 w)/\q0+g0 x+g0 y<=p+1+g0 (f7 o x y):=by
   by_cases cc:f9 x\/f9 y
   · refine ⟨p,bk,hp,?_,fun _ h=>h,?_⟩
     · have fc:∀ (o w:B) (z:f5 R),g2 bk z->g2 bk (f7 o (fun _=>w) z):=fun o w z hz=>by cases o<;>cases w;exact .inr (.inl ⟨false,rfl⟩);exact (show f7 false (fun _=>true) z=z from funext fun _=>bta _).symm▸hz;exact (show f7 true (fun _=>false) z=z from funext fun _=>bfo _).symm▸hz;exact .inr (.inl ⟨true,rfl⟩)
       rcases cc with ⟨w,rfl⟩ | ⟨w,rfl⟩;exact fc o w y hy;rw [show f7 o x _ =f7 o (fun _=>w) x from funext fun t=>by cases o;exact Bool.and_comm ..;exact Bool.or_comm ..];exact fc o w x hx
     · have bc:f9 x->f9 y->f9 (f7 o x y):=fun ⟨_,e1⟩ ⟨_,e2⟩=>by subst e1 e2;cases o<;>exact ⟨_,rfl⟩
       by_cases ca:f9 x<;>by_cases cb:f9 y<;>simp only [g0,ca,cb,it_,if_]<;>first | (simp only [bc ca cb,it_];omega) | omega | exact False.elim (cc.elim ca cb)
   · exact ⟨p+1,_,⟨o,bk,x,y,hp,hx,hy,rfl⟩,.inl (.head _),fun _=>h3 _,by simp only [g0,show ¬f9 x from (cc <| .inl ·),show ¬f9 y from (cc <| .inr ·),if_];omega⟩
  obtain ⟨q0,b0,hq0,hz,inc,le0⟩:=ext;rw [<-eq] at hz le0;rw [cx,cy] at le0
  obtain ⟨q,W,hW,hv,hl⟩:=ih tl hq0 fun w hw=>by rcases mc.mp hw with rfl | hh;exact hz;apply inc;apply s';rcases h6 hh with rfl | hh;exact .head _;exact .tail _ (mc.mpr (h6 hh))
  have he:g1 ws=g0 a+(g0 b+g1 r):=a0s (pm.symm.map g0)
  have mk:∀ (z:f5 R) xs k,g1 xs<=g1 (b2 k z xs):=fun _ _ k=>by cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
  have:=mk a (b2 v b r) u;have:=mk b r v
  change q+(g0 (f8 op a b)+g1 (b2 u a (b2 v b r)))<=q0+s at hl;exact ⟨q,W,hW,hv,by omega⟩
def h8 (a:a3):f5 a4:=(c1 · a)
def h9 (f:f5 a4):a3:=(BitVec.ofBoolListLE (ofFn f)).cast length_ofFn
theorem j0 (f:f5 a4) (r:a4):c1 r (h9 f)=f r:=by simp only [c1,h9,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,gd,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem j1 (v:a3):h9 (h8 v)=v:=c6 (j0 (h8 v))
theorem j4 (d:Nat) (a b:a3):h8 (a8 d a b)=f8 d (h8 a) (h8 b):=funext fun r=>by simp only [h8,c5,f8];split;rfl;split;rfl;split<;>rfl
theorem j5 {t u} (f:t->u) (d:B) (a:t) (l:L t):(b2 d a l).map f=b2 d (f a) (l.map f):=by cases d<;>rfl
theorem j6 {t} (k:B) (a:t) (l:L t) (n:l.Nodup) (h:a ∉ l):(b2 k a l).Nodup:=by cases k;exact n;exact nc.mpr ⟨h,n⟩
theorem j7 {T:a3} {k S} (h:b3 T k S):g5 (h8 T) k (S.map h8):=by
 induction k generalizing S with
 | zero=>exact h.1.symm.map h8
 | succ _ ih=>obtain ⟨a,b,r,d,u,v,hd,hp,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,j4] at h1;exact ⟨d,u,v,h8 a,h8 b,r.map h8,hd,hp.map h8,h1⟩
theorem k0 {bk:L (f5 a4)} {a} (h:g2 bk a):e0 ((bk.map h9).map c7) (h9 a):=by
 rcases h with m | ⟨b,rfl⟩ | m
 · exact .inl (m3m (m3m m))
 · exact e6 (by cases b;exact .inl (c6 fun i=>(j0 _ i).trans (c2 i).symm);exact .inr (c6 fun i=>(j0 _ i).trans (c3 i).symm))
 · exact .inl (by rw [<-d1,<-show h9 (f6 a)=a7 (h9 a) from c6 fun r=>by rw [j0,c4,j0];rfl];exact m3m (m3m m))
def k2 (a:a3):B:= !(c1 0 a)
theorem k3 {w:L a3} (h:w.all k2=true):w.map c7=w:=
 (map_congr_left fun a ha=>by have hw:=ae.mp h a ha;simp only [k2,bn] at hw;simp only [c7,hw,bf,if_];rfl).trans (map_id w)
theorem k5 {T k S} (h:b3 T k S) {r s:a4} (df:c1 r T≠c1 s T):∃ a ∈ S,c1 r a≠c1 s a:=by
 induction k generalizing S with
 | zero=>exact ⟨T,h.1.mem_iff.mpr (.head _),df⟩
 | succ _ ih=>
  obtain ⟨a,b,_,_,_,_,_,hp,_,_,_,_,_,_,_,tl⟩:=h;obtain ⟨v,hv,hd⟩:=ih tl
  rcases mc.mp hv with rfl | hu
  · by_cases e:c1 r a=c1 s a;exact ⟨b,hp.mem_iff.mp (.tail _ (.head _)),fun q=>hd (by rw [c5,c5,e,q])⟩;exact ⟨a,hp.mem_iff.mp (.head _),e⟩
  · refine ⟨v,hp.mem_iff.mp ?_,hd⟩;rcases h6 hu with rfl | hu;exact .head _;rcases h6 hu with rfl | hu;exact .tail _ (.head _);exact .tail _ (.tail _ hu)
def k8 (rt:L a3) (T:a3) (L:Nat):Prop:=∀ p bk,g4 (rt.map h8) p bk->g2 bk (h8 T)->L<=p
def k9 (T:a3) (c:Nat) (S:L a3):Prop:=∀ k,k<=c->¬b3 T k S
theorem m0 {T c S S'} (p:S.Perm S') (h:k9 T c S):k9 T c S':=fun k hk r=>h k hk (b7 p.symm r)
def m1 (T:a3) (rt:L a3) (a:a3):Prop:=∃ r s:a4,c1 r T≠c1 s T/\∀ v ∈ rt,v≠a->c1 r v=c1 s v
theorem m2 {rt T L} (hp:a9 T) (nT:k2 T=true) (nd:rt.Nodup) (nR:rt.all k2=true) (es:∀ a ∈ rt,m1 T rt a) (no:k9 T L rt):k8 rt T (L+1):=by
 intro p bk h ha
 have k1:∀ {p bk},g4 (rt.map h8) p bk->∀ {k S},b3 T k S->(∀ a ∈ S,a ∈ (bk.map h9).map c7)->∃ l V,l<=p+k/\b3 T l V/\∀ a ∈ V,a ∈ rt:=by
  intro p bk hp';induction p generalizing bk with
  | zero=>subst hp';intro k S r u;simp only [map_map,Function.comp_def,j1,map_id',k3 nR] at u;exact ⟨k,S,by omega,r,u⟩
  | succ p ih=>
   obtain ⟨d,b0,a,b,h0,ha',hb',rfl⟩:=hp';intro k S r u
   rw [mp,mp,show h9 (f7 d a b)=d4 d (h9 a) (h9 b) from c6 fun q=>by rw [j0,d5,j0,j0];cases d<;>rfl] at u
   obtain ⟨k',S',hk,r',s'⟩:=f0 (c:=1) r ((e5 d (k0 ha') (k0 hb')).imp id (⟨rfl,·⟩)) fun x m=>(mc.mp (u x m)).elim (fun e=>ma.mpr (.inr (ms.mpr e))) (ma.mpr <| .inl ·)
   obtain ⟨l,V,hl,hr,hs⟩:=ih h0 r' s';exact ⟨l,V,by omega,hr,hs⟩
 have hm:=k0 ha;rw [j1] at hm;unfold e0 at hm;rw [show c7 T=T by simp only [k2,bn] at nT;simp only [c7,nT,bf,if_]] at hm
 obtain ⟨k,S,hk,r,hs⟩:=k1 h (k:=0) (S:=[T]) ⟨.refl _,hp⟩ fun a ha=>ms.mp ha▸hm.resolve_right (· hp)
 have sub:∀ a ∈ rt,a ∈ S:=fun a ha=>by obtain ⟨x,y,hd,iso⟩:=es a ha;obtain ⟨v,hv,hdv⟩:=k5 r hd;by_cases e:v=a;exact e▸hv;exact False.elim (hdv (iso v (hs v hv) e))
 exact Nat.le_of_not_lt fun sm=>no k (by omega) (b7 (a0 nd (Nat.le_antisymm (a0l nd sub) (a0l (b8 r) hs)) sub).symm r)
theorem m3 {v:a3} (hv:a9 v):¬f9 (h8 v):=fun ⟨b,h⟩=>by cases b;exact hv.1 (c6 fun i=>(congrFun h i).trans (c2 i).symm);exact hv.2 (c6 fun i=>(congrFun h i).trans (c3 i).symm)
def m4 (a:Nat):a3:=BitVec.ofNat 64 a
def m5:Nat:=18446744073709551615
def m6 (w p:Nat):B:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem m7 (w p:Nat):m6 w p=w.testBit p:=by
 unfold m6;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w/2^p%2==1)=(w/2^p%2!=0);rcases m2o (w/2^p) with h | h<;>rw [h]<;>rfl
def m8 (w m:Nat):B:= !(Nat.beq (Nat.land w m) 0)
def m9:Nat->Nat | 0=>12297829382473034410 | 1=>14757395258967641292 | 2=>17361641481138401520 | 3=>18374966859414961920 | 4=>18446462603027742720 | _=>18446744069414584320
def n0 (o a b:Nat):Nat:=bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem n1 (r:a4) (a:Nat):c1 r (m4 a)=a.testBit r.val:=by simp only [c1,m4,BitVec.getLsbD_ofNat,r.isLt,dt,bta]
theorem n2 (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem n3 (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem n4 (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor ..
theorem n5 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by cases e:Nat.beq a b;rfl;exact absurd (be e) h
theorem n6 (w p:Nat):m8 w (Nat.pow 2 p)=w.testBit p:=by
 unfold m8;cases hw:w.testBit p
 · rw [show Nat.land w (Nat.pow 2 p)=0 from eqb fun i=>by rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,bz];by_cases hi:p=i;subst hi;rw [hw];rfl;simp only [hi,df,baf]];rfl
 · rw [n5 fun hz=>by have h:=congrArg (·.testBit p) hz;rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,bat,hw,bz] at h;cases h];rfl
theorem n7 (o a b:Nat):m4 (n0 o a b)=a8 o (m4 a) (m4 b):=c6 fun r=>by
 rw [c5,n1,n1,n1]
 by_cases h0:o=0;subst h0;exact Nat.testBit_and ..
 by_cases h1:o=1;subst h1;exact Nat.testBit_or ..
 by_cases h2:o=2
 · subst h2;change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
 · unfold n0;rw [n5 h0,n5 h1,n5 h2];simp only [bcf,h0,h1,h2,if_,n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
theorem o0 {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:m4 a=m4 b):a=b:=by have:=congrArg BitVec.toNat h;simpa only [m4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def o1 (R:LN):L a3:=R.map (m4 <| m9 ·)
def LowN (u:B) (R:LN) (T L:Nat):Prop:=u=true->k8 (o1 R) (m4 T) L
def baseOK (T:Nat) (R:LN) (E:L N3):B:=decide (T<2^64)&& !(T.testBit 0)&&(E.map Prod.fst==R)&& !R.isEmpty&&decide (o1 R).Nodup&&R.all (fun i=> !((m9 i).testBit 0))&&E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1!=T.testBit e.2.2)&&R.all (fun i=>i==e.1||(m9 i).testBit e.2.1==(m9 i).testBit e.2.2))
theorem o3 {T R E} (h:baseOK T R E=true):T<2^64/\k2 (m4 T)=true/\(o1 R).Nodup/\(o1 R).all k2=true/\(∀ a ∈ o1 R,m1 (m4 T) (o1 R) a)/\a9 (m4 T):=by
 simp only [baseOK,ba,decide_eq_true_eq,bq,bn,ae] at h
 obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,ne⟩,nd⟩,pr⟩,he⟩:=h
 have es:∀ a ∈ o1 R,m1 (m4 T) (o1 R) a:=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;rw [<-hE] at hi;obtain ⟨e,m,rfl⟩:=mm.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e m
  refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,fun eq=>by rw [n1,n1] at eq;simp only [eq,bne_self_eq_false,bf] at h3,fun v hv q=>?_⟩
  obtain ⟨j,hj,rfl⟩:=mm.mp hv;rw [n1,n1];have:=h4 j hj;simp only [bo,bq] at this;exact this.elim (fun h=>absurd (congrArg (m4 <| m9 ·) h) q) id
 refine ⟨hT,by have:c1 0 (m4 T)=false:=(n1 0 T).trans h0;simp only [k2,this,bnf],nd,ae.mpr fun a ha=>by obtain ⟨i,hi,rfl⟩:=mm.mp ha;have:c1 0 (m4 (m9 i))=false:=(n1 0 _).trans (pr i hi);simp only [k2,this,bnf],es,?_⟩
 cases R with | nil=>cases ne | cons i _=>obtain ⟨r,s,hd,_⟩:=es (m4 (m9 i)) (m3m (.head _));exact ⟨fun q=>hd (by rw [q,c2,c2]),fun q=>hd (by rw [q,c3,c3])⟩
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2<=R.length):LowN u R T (K+1):=fun _=>
 have b:=o3 hB;m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 fun k hk r=>by have:=c0 r;rw [o1,length_map] at this;omega
theorem o5:∀ (i:Fin 6) (q:a4),(m9 i.val).testBit q.val=q.val.testBit i.val:=by decide+kernel
def o8 (b:B):Nat:=bif b then 1 else 0
def o9 (r:LN) (a b z:Nat) (u v:B):L a3:=m4 z::b2 u (m4 a) (b2 v (m4 b) (r.map m4))
def p0 (z:Nat) (l:LN):B:=l.any (Nat.beq · z)
def p1 (r:LN) (a b z:Nat) (u v:B):LN:=z::(bif u then a::(bif v then b::r else r) else bif v then b::r else r)
theorem p2 (r:LN) (a b z:Nat) (u v:B):(p1 r a b z u v).map m4=o9 r a b z u v:=by cases u<;>cases v<;>rfl
def p5:L t->Nat->Option t | [],_=>none | x::_,0=>some x | _::xs,n+1=>p5 xs n
theorem p6:∀ {l:L t} {n:Nat} {x:t},p5 l n=some x->x ∈ l | [],_,_,h=>by cases h | _::_,0,_,h=>by cases h;exact .head _ | _::_,_+1,_,h=>.tail _ (p6 h)
def p7:LN->B | []=>true | [x]=>Nat.blt x (2^64) | x::y::l=>Nat.blt x y&&p7 (y::l)
theorem p8 {l:LN} (h:p7 l=true):l.Pairwise (·<·)/\∀ x ∈ l,x<2^64:=by
 induction l with
 | nil=>exact ⟨.nil,fun _ h=>by cases h⟩
 | cons x l ih=>cases l with
  | nil=>simp only [p7,bl] at h;exact ⟨pairwise_cons.mpr ⟨fun _ m=>(by cases m),.nil⟩,fun v hv=>ms.mp hv▸h⟩
  | cons y l=>
   simp only [p7,ba,bl] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=pairwise_cons.mp i1
   exact ⟨pairwise_cons.mpr ⟨fun v hv=>(mc.mp hv).elim (·▸h.1) (Nat.lt_trans h.1 <| hy.1 v ·),i1⟩,fun v hv=>(mc.mp hv).elim (·▸Nat.lt_trans h.1 (i2 y (.head _))) (i2 v)⟩
def LevelN (u:B) (T k:Nat) (Ws:L LN):Prop:=u=true->∀ s ∈ Ws,k9 (m4 T) k (s.map m4)
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1++D2):=fun hu s hs=>(ma.mp hs).elim (h1 hu s) (h2 hu s)
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W') (h:W'.contains (R.map m9)=true):LowN u R T (K+1):=fun hu=>by
 have b:=o3 hB;apply m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
 simp only [cm,decide_eq_true_eq] at h;simpa only [o1,map_map,Function.comp_def] using hI hu (R.map m9) h
def q3 {R S:Type} (f:S->R) (a:f5 R):f5 S:=(a <| f ·)
theorem q5 {R S:Type} (f:S->R) {g s ws} (h:g5 g s ws) (nc:¬f9 (q3 f g)) {rt:L (f5 S)} {p bk L} (hp:g4 rt p bk) (hs:∀ a ∈ ws.map (q3 f),g2 bk a) (hl:∀ q bs,g4 rt q bs->g2 bs (q3 f g)->L<=q):
  L+g1 (ws.map (q3 f))<=p+s:=by
 have qr:∀ {s ws},g5 g s ws->g5 (q3 f g) s (ws.map (q3 f)):=by
  intro s;induction s with
  | zero=>intro _ h;exact h.map (q3 f)
  | succ _ ih=>
   intro _ ⟨o,u,v,a,b,r,hd,pm,tl⟩
   have h1:=ih tl;rw [mp,j5,j5,show q3 f (f8 o a b)=f8 o (q3 f a) (q3 f b) by unfold q3 f8;split;rfl;split;rfl;split<;>rfl] at h1
   exact ⟨o,u,v,q3 f a,q3 f b,r.map (q3 f),hd,pm.map (q3 f),h1⟩
 obtain ⟨q,bs,hq,ht,hle⟩:=h7 nc (qr h) rt hp hs;have:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×LN×B
def SliceProp (u:B) (R:LN) (T:Nat) (s:SliceD):Prop:=
 u=true->(∃ (f:a4->a4) (rt:L a3),(∀ r,c1 (f r) (m4 s.1)=true)/\(∀ a ∈ o1 R,g2 (rt.map h8) (q3 f (h8 a)))/\¬f9 (q3 f (h8 (m4 T)))/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->s.2.1<=p)/\∀ v ∈ s.2.2.1,v ∈ R
def q6:LN->B | []=>true | x::xs=> !(xs.contains x)&&q6 xs
def q8:LN->Nat->Nat->Nat | [],w,_=>w | v::vs,w,r=>q8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r/2)
theorem q9 (v i:Nat) (b:B):(if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b;exact bz _;simp only [↓reduceIte,bta,show Nat.pow 2 v=2^v from rfl,Nat.testBit_two_pow];by_cases h:i=v;subst h;simp only [dt];simp only [h,Ne.symm h,df]
theorem r1 (vs:LN) (w r i:Nat) (hi:i ∉ vs):(q8 vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with | nil=>rfl | cons v vs ih=>rw [q8,ih _ _ (hi <| .tail _ ·),n3,q9,decide_eq_false (fun h:i=v=>hi (h▸.head _)),baf,bof]
def r3 (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w:Nat) (fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8 vs w r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSlice {u R T E R' E' G d L vs w fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3 u R T R' G d vs w fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨_,w6⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8 vs w r.val,r0 vs w r.val w6 fun v hv=>R6 v (hvs v hv).1⟩
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases iv:i ∈ vs
  · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
    rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
    exact .inl (m3m (m3m jR))
  · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r)];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def u3 (d v:Nat):B:=let m:=Nat.land v d;Nat.beq m 0||Nat.beq m d
def r5 (d v:Nat):Nat:=bif u3 d v then 1 else 0
def r6 (d:Nat):LN->Nat | []=>0 | v::l=>Nat.add (r5 d v) (r6 d l)
def r7 (u:B) (P:LN):L N3->LN | []=>P | c::cs=>r7 u (bif (u||Nat.blt c.1 2) then P++[n0 c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def r8 (d:Nat) (vs:LN):LN:=vs.map fun v=>Nat.land (m9 v) d
abbrev r9 (f:a4->a4) (v:Nat):f5 a4:=q3 f (h8 (m4 v))
def t0 (f:a4->a4) (bk:L (f5 a4)) (P:LN):Prop:=∀ v ∈ P,g2 bk (r9 f v)
theorem t1 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r9 f (Nat.land v d)=r9 f v:=funext fun r=>by have h:=dm r;rw [n1] at h;unfold r9 q3 h8;rw [n1,n1,n2,h,bat]
theorem t5 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r5 d v<=g0 (r9 f v):=by
 unfold r5;cases h:u3 d v;exact Nat.zero_le _
 have c:f9 (r9 f v):=by rw [<-t1 dm v];unfold u3 at h;rw [bo] at h;rcases h with h | h;exact ⟨false,funext fun r=>by rw [be h];exact (n1 (f r) 0).trans (bz _)⟩;exact ⟨true,funext fun r=>by rw [be h];exact dm r⟩
 simp only [g0,c,↓reduceIte];exact Nat.le_refl 1
theorem t7 {f:a4->a4} {rt bk p P} (o a b:Nat) (hr:g4 rt p bk) (hP:t0 f bk P) (ha:g2 bk (r9 f a)) (hb:g2 bk (r9 f b)):
  ∃ nxt,g4 rt (p+1) nxt/\t0 f nxt P/\g2 nxt (r9 f (n0 o a b))/\∀ v,g2 bk v->g2 nxt v:=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\∀ x y,a8 o x y=a8 e x y:=if h:o<4 then ⟨o,h,fun _ _=>rfl⟩ else ⟨3,by decide,fun x y=>by simp only [a8,show o≠0 by omega,show o≠1 by omega,show o≠2 by omega,Nat.reduceEqDiff,if_]⟩
 have hn:r9 f (n0 o a b)=f8 e (r9 f a) (r9 f b):=by unfold r9;rw [n7,eq,j4];unfold q3 f8;split;rfl;split;rfl;split<;>rfl
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=h5 he ha hb
 exact ⟨_,⟨op,bk,x,y,hr,hx,hy,rfl⟩,fun v hv=>h3 _ (hP v hv),by rw [hn,e1];exact .inl (.head _),fun _=>h3 _⟩
abbrev u0:=Nat×Nat×Nat×LN
def u1 (d:Nat) (P:LN) (m:Nat):B:=let dm:=Nat.xor d m;P.any fun x=>Nat.beq x m||Nat.beq x dm
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B) (c:u0):B:=
 match u2 c.1 c.2.2.2 r 0 with
 | none=>false
 | some s0=>
  let ma:=Nat.land a c.1;let ca:=Nat.beq ma 0||Nat.beq ma c.1
  if u&& !(ca||u1 c.1 c.2.2.2 ma) then false else
  let mb:=Nat.land b c.1;let cb:=Nat.beq mb 0||Nat.beq mb c.1
  if v&& !(cb||u1 c.1 c.2.2.2 mb) then false else
  let mz:=Nat.land z c.1;let cz:=Nat.beq mz 0||Nat.beq mz c.1
  let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
  if cz||u1 c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s)
  else (ca||u1 c.1 c.2.2.2 ma)&&(cb||u1 c.1 c.2.2.2 mb)&&Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,u1,bo,an] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | ⟨x,hx,h | h⟩
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · exact be h▸hP' x hx
  · have e:=hP' x hx;rw [be h,show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
 have u5:∀ (l:LN) acc s0,u2 d P l acc=some s0->(∀ w ∈ l,g2 bk (r9 f w))/\acc+r6 d l=s0:=fun l=>by
  induction l with
  | nil=>intro _ _ h;simp only [u2,Option.some.injEq] at h;exact ⟨fun _ hv=>(by cases hv),by dsimp only [r6];omega⟩
  | cons w ws ih=>
   intro acc s0 h;unfold u2 at h;dsimp only at h
   cases hc:u3 d w
   · have c':=hc;unfold u3 at c';simp only [c',bf,↓reduceIte] at h
     cases ha:u1 d P (Nat.land w d);simp only [ha,bf,↓reduceIte] at h;cases h
     simp only [ha,↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih acc s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [ha,Bool.or_true])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simpa only [bcf,Nat.add_eq,Nat.zero_add] using i2⟩
   · have c':=hc;unfold u3 at c';simp only [c',↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih (Nat.add acc 1) s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [hc,Bool.true_or])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simp only [bct,Nat.add_eq] at i2 ⊢;omega⟩
 have hk:∀ (p c' u':B) {m:B},(if p&& !(c'||u') then false else m)=true->(p=true->(c'||u')=true)/\m=true:=fun p c' u' {m} h=>by
  cases p;exact ⟨fun h=>(by cases h),h⟩;cases hu:c'||u';simp only [hu,bnf,bta,↓reduceIte] at h;cases h;simp only [hu,bnt,baf,bf,↓reduceIte] at h;exact ⟨fun _=>rfl,h⟩
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h;obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP a') (av hP b')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at lt;unfold u3 at hs;rwa [hs] at lt⟩
   · have z':=hz;unfold u3 at z';simp only [z',↓reduceIte,bl] at h
     exact ⟨_,bk,hr,hP,av hP hz,fun _ h=>h,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
  obtain ⟨q,b',r1,r2,r3,adv,r4⟩:=key;intro k' hkl run
  have km:((o9 r a b (n0 o a b) u v).map h8).map (q3 f)=r9 f (n0 o a b)::b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f))):=by simp only [o9,mp,j5,map_map,Function.comp_def,r9]
  have sp:∀ w ∈ ((o9 r a b (n0 o a b) u v).map h8).map (q3 f),g2 b' w:=by
   rw [km];intro w hw;rcases mc.mp hw with rfl | hw;exact r3
   have m2:∀ {c:B} {x:f5 a4} {l},w ∈ b2 c x l->(c=true/\w=x)\/w ∈ l:=fun {c}=>by cases c;exact .inr;exact fun h=>(mc.mp h).imp (⟨rfl,·⟩) id
   rcases m2 hw with ⟨hu,rfl⟩ | hw;exact av r2 (hka hu)
   rcases m2 hw with ⟨hv,rfl⟩ | hw;exact av r2 (hkb hv)
   obtain ⟨x,hx,rfl⟩:=mm.mp hw;exact adv _ (h1 x hx)
  have bd:=q5 f (j7 run) nc r1 sp lo;rw [km] at bd
  change cL+(g0 (r9 f (n0 o a b))+g1 (b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f)))))<=q+k' at bd
  have mk:∀ kp a (l:L (f5 a4)),(bif kp then r5 d a else 0)+g1 l<=g1 (b2 kp (r9 f a) l):=fun kp a l=>by cases kp;simp only [b2,bcf,bf,if_,Nat.zero_add,Nat.le_refl];exact Nat.add_le_add_right (t5 dm a) _
  have m3:∀ l:LN,r6 d l<=g1 (l.map (r9 f)):=fun l=>by induction l with | nil=>exact Nat.le_refl 0 | cons w _ ih=>rw [mp];exact Nat.add_le_add (t5 dm w) ih
  have:=mk u a (b2 v (r9 f b) (r.map (r9 f)));have:=mk v b (r.map (r9 f));have:=m3 r;have:=t5 dm (n0 o a b);omega
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,r7 u (r8 s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z:L SliceD} {C:L (Nat×L N3)} (hZ:∀ s ∈ Z,SliceProp u R T s) (hC:C.all (Nat.blt ·.1 Z.length)=true):u=true->∀ c ∈ C.map (mkCut u Z),u9 R T c:=fun hu c hc=>by
 subst hu;obtain ⟨q,hq,rfl⟩:=mm.mp hc
 have hi:q.1<Z.length:=by simpa only [bl] using ae.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by rw [gd,getElem?_eq_getElem hi];exact getElem_mem hi
 obtain ⟨⟨f,rt,dm,bs,nc,lo⟩,hv⟩:=hZ _ hm rfl
 have t9:∀ (cs:L N3) {bk p P},g4 (rt.map h8) p bk->t0 f bk P->∃ n,g4 (rt.map h8) (p+cs.length) n/\t0 f n (r7 true P cs):=fun cs=>by
  induction cs with
  | nil=>exact fun hr hP=>⟨_,hr,hP⟩
  | cons c cs ih=>
   intro bk p P hr hP
   have gd0:∀ i,g2 bk (r9 f (P.getD i 0)):=fun i=>by rw [gd];cases h:P[i]? with | none=>exact .inr (.inl ⟨false,funext fun r=>(n1 (f r) 0).trans (bz _)⟩) | some a=>exact hP a (mem_of_getElem? h)
   obtain ⟨n,h1,h2,h3,_⟩:=t7 c.1 _ _ hr hP (gd0 c.2.1) (gd0 c.2.2)
   obtain ⟨o,o1,o2⟩:=ih h1 fun v hv=>(ma.mp hv).elim (h2 v) (ms.mp ·▸h3)
   exact ⟨o,by rw [lc,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
 have g0':g4 (rt.map h8) 0 (rt.map h8):=rfl
 obtain ⟨bk,b1,b2⟩:=t9 q.2 g0' fun v hv'=>by obtain ⟨j,hj,rfl⟩:=mm.mp hv';rw [t1 dm];exact bs _ (m3m (hv j hj))
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def v1 (f:a4->a4) (a:a3):=h9 fun r=>c1 (f r) a
theorem v3 (f:a4->a4) (o:∀ y,∃ x,f x=y) {a b:a3} (h:v1 f a=v1 f b):a=b:=c6 fun r=>by obtain ⟨x,hx⟩:=o r;have e:=congrArg (c1 x) h;simp only [v1,j0,hx] at e;exact e
theorem v4 {T k S} (h:b3 T k S) (f:a4->a4) (o:∀ y,∃ x,f x=y):b3 (v1 f T) k (S.map (v1 f)):=by
 have vb:∀ d a b,v1 f (a8 d a b)=a8 d (v1 f a) (v1 f b):=fun d a b=>c6 fun r=>by simp only [v1,j0,c5]
 have pp:∀ v,a9 v->a9 (v1 f v):=fun v p=>⟨fun e=>p.1 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c2]).symm)),fun e=>p.2 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c3]).symm))⟩
 induction k generalizing S with
 | zero=>exact ⟨h.1.map (v1 f),pp _ h.2⟩
 | succ _ ih=>
  obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,hf,r1,r2,nr,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,vb] at h1
  have ni:∀ x (l:L a3),x ∉ l->v1 f x ∉ l.map (v1 f):=fun x l hx m=>by obtain ⟨y,hy,q⟩:=mm.mp m;exact hx (v3 f o q▸hy)
  exact ⟨v1 f a,v1 f b,r.map (v1 f),d,u,v,hd,hp.map (v1 f),pp _ ha,pp _ hb,fun q=>e (v3 f o q),vb d a b▸ni _ _ hf,ni _ _ r1,ni _ _ r2,a2 nr fun _ _ _ _=>v3 f o,h1⟩
def v5:Nat->Nat | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360 | 3=>280375465148160 | _=>4294901760
def v6:Nat->Nat | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760 | 3=>71776119077928960 | _=>281470681743360
def v7:Nat->Nat | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495 | 3=>18374687579166474495 | _=>18446462598732906495
def v8:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def v9 (i v:Nat):Nat:=Nat.lor (Nat.lor (Nat.land v (v7 i)) (Nat.land v (v5 i)<<<v8 i)) (Nat.land v (v6 i)>>>v8 i)
def x0 (i:Nat) (r:a4):a4:=if (v5 i).testBit r.val then Fin.ofNat 64 (r.val+v8 i) else if (v6 i).testBit r.val then Fin.ofNat 64 (r.val - v8 i) else r
def x1 (i:Nat) (r:a4):Prop:=
 ((v7 i).testBit r.val=true/\(x0 i r).val=r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\v8 i<=r.val/\(x0 i r).val=r.val - v8 i/\(v5 i).testBit (r.val - v8 i)=true/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\(x0 i r).val=v8 i+r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=true)
theorem x2:∀ (i:Fin 5) (r:a4),x1 i.val r/\x0 i.val (x0 i.val r)=r:=by unfold x1;decide+kernel
theorem x3 (i:Nat) (hi:i<5) (v:Nat):m4 (v9 i v)=v1 (x0 i) (m4 v):=c6 fun r=>by
 simp only [v1,j0,n1,v9,n3,Nat.testBit_shiftRight,n2,show (Nat.land v (v5 i)<<<v8 i).testBit r.val=(decide (v8 i<=r.val)&&(v.testBit (r.val - v8 i)&&(v5 i).testBit (r.val - v8 i))) by rw [<-n2];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (v5 i))]
 rcases (x2 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (x0 i r).val=r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [bat,baf,bof];rw [h3];simp only [baf,bof,bat]
 · change (x0 i r).val=r.val - v8 i at h3;rw [h3,h1,h4,h5,decide_eq_true h2];simp only [baf,bat,bta,bfo,bof]
 · change (x0 i r).val=v8 i+r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [baf,bfo,bat];rw [h3];simp only [baf,bfo,bat]
def x4 (l:LN) (v:Nat):Nat:=l.foldl (fun v i=>v9 i v) v
theorem x5:∀ (l:LN) (_ :∀ i ∈ l,i<5) {a b:Nat},m4 (x4 l a)=m4 (x4 l b)->m4 a=m4 b
 | [],_,_,_,h=>h
 | i::l,hl,a,b,h=>by have hi:=hl i (.head _);have e:=x5 l (fun j hj=>hl j (.tail _ hj)) h;rw [x3 i hi a,x3 i hi b] at e;exact v3 (x0 i) (fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩) e
def x6 (T:Nat) (l:LN):B:=l.all (Nat.blt · 5)&&Nat.beq (x4 l T) T
theorem x7 {T k} (l:LN) (hT:x6 T l=true) (s:LN) (h:k9 (m4 T) k ((s.map (x4 l)).map m4)):k9 (m4 T) k (s.map m4):=by
 simp only [x6,ba,ae,bl] at hT
 have hp:∀ (l:LN),(∀ i ∈ l,i<5)->∀ T (s:LN),k9 (m4 (x4 l T)) k ((s.map (x4 l)).map m4)->k9 (m4 T) k (s.map m4):=fun l=>by
  induction l with
  | nil=>exact fun _ _ s hs=>by rwa [show s.map (x4 [])=s from map_id s] at hs
  | cons i l ih=>
   intro hl T s hs;have hi:=hl i (.head _)
   have s':=ih (fun j hj=>hl j (.tail _ hj)) (v9 i T) (s.map (v9 i)) (by rwa [show (s.map (v9 i)).map (x4 l)=s.map (x4 (i::l)) by rw [map_map];rfl])
   intro k' hk run;have r2:=v4 run (x0 i) fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩
   rw [<-x3 i hi T,<-show (s.map (v9 i)).map m4=(s.map m4).map (v1 (x0 i)) by simp only [map_map,Function.comp_def,x3 i hi]] at r2;exact s' k' hk r2
 exact hp l hT.1 T s (by rw [be hT.2];exact h)
abbrev y3:=Nat×Nat×Nat×Nat×Nat×Nat
abbrev y4:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat×B
def mkKwM (_ :y3):y4:=(0,0,0,0,0,0,0,0,false)
def ofL:LN->Nat | []=>0 | x::xs=>Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem z1 {v i:Nat} (h:v<2^i):v.testBit i=false:=by rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
theorem z3:∀ i a b,(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&& !(b.testBit i)):=fun i=>by
 have hm:∀ a b,(a&&&b)%2=a%2*(b%2):=fun a b=>by have t:=Nat.testBit_and a b 0;simp only [Nat.testBit_zero] at t;rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rcases m2o (a&&&b) with h3 | h3<;>rw [h1,h2,h3] at t ⊢<;>first | rfl | cases t
 induction i with
 | zero=>intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b;change (a - (a&&&b)).testBit 0=_;simp only [Nat.testBit_zero];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m ⊢<;>have:(a - (a&&&b))%2=a%2 - (a&&&b)%2:=(by omega)<;>rw [this,h1,m]<;>decide
 | succ i ih=>
  intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b
  have hd:(a&&&b)/2=a/2&&&b/2:=by simpa only [Nat.pow_one] using @Nat.and_div_two_pow a b 1
  have hs:(a - (a&&&b))/2=a/2 - (a/2&&&b/2):=by rw [<-hd];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m<;>omega
  change (a - (a&&&b)).testBit (i+1)=_;rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,hs];exact ih (a/2) (b/2)
def z7 (N:Nat):Nat->Nat | 0=>0 | m+1=>Nat.add 1 (Nat.mul (z7 N m) (Nat.pow 2 N))
theorem z8 (N:Nat):∀ m x,x<2^N->Nat.mul x (z7 N m)<2^(m*N)
 | 0,_,_=>by simp only [z7,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=z8 N m x hx;change x*z7 N m<_ at ih;change x*(1+z7 N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,<-Nat.mul_assoc,Nat.succ_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul,Nat.add_comm];exact Nat.add_lt_add_left hx _) (Nat.mul_le_mul_right _ ih)
theorem z9 (N:Nat):∀ m x,x<2^N->∀ i j,i<m->j<N->(Nat.mul x (z7 N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,_,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  rw [show Nat.mul x (z7 N (m+1))=2^N*Nat.mul x (z7 N m)+x by change x*(1+z7 N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<-Nat.mul_assoc,Nat.mul_comm _ (2^N)];rfl,Nat.testBit_two_pow_mul_add _ hx]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,it_]
  | succ i'=>have h0:¬(Nat.succ i'*N+j<N):=(by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega);simp only [h0,↓reduceIte];rw [Nat.succ_mul,show i'*N+N+j - N=i'*N+j by omega];exact z9 N m x hx i' j (by omega) hj
def aa0 (bm pn w:Nat):LN->Nat | []=>0 | m::ms=>Nat.lor (bif m8 w m then bm else 0) (Nat.mul (aa0 bm pn w ms) pn)
theorem aa1 (N w:Nat):∀ P:LN,aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [map_nil,aa0,length_nil,Nat.zero_mul,Nat.pow_zero];decide
 | p::ps=>by
  simp only [mp,aa0,lc,Nat.succ_mul,n6]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) (pl (Nat.le_add_left N _))) ?_
  change aa0 _ _ _ _*2^N<2^(ps.length*N+N);rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right (aa1 N w ps) (Nat.two_pow_pos N)
theorem aa2 (N w:Nat):∀ (P:LN) i j (_ :i<P.length) (_ :j<N),(aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by cases hi
 | p::ps,i,j,hi,hj=>by
  simp only [mp,aa0,n3,n6];let A:=aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))
  have hb:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  have hs:∀ k,(Nat.mul A (Nat.pow 2 N)).testBit k=(decide (k>=N)&&A.testBit (k - N)):=fun k=>by change (A*2^N).testBit k=_;rw [<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,getElem_cons_zero];rw [hs,decide_eq_false (by omega),bfa,bof];cases w.testBit p;exact bz _;change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  | succ i'=>
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=z1 (Nat.lt_of_lt_of_le hb (pl (by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega)))
   simp only [getElem_cons_succ];rw [h1,bfo,hs,Nat.succ_mul,decide_eq_true (by omega),bta,show i'*N+N+j - N=i'*N+j by omega]
   exact aa2 N w ps i' j (Nat.lt_of_succ_lt_succ hi) hj
theorem aa6 {T k:Nat} {P Q l:LN} {m:Nat} (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true) (hQ:Q.all (fun q=>Nat.blt q 64&& !(T.testBit q))=true) (hlt:m<2^(P.length*Q.length)) (hne:Nat.beq m (2^(P.length*Q.length) - 1)=false) (hcov:∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]):k9 (m4 T) k (l.map m4):=by
 have hex:∃ idx<P.length*Q.length,m.testBit idx=false:=Classical.byContradiction fun h=>by
  have heq:m=2^(P.length*Q.length) - 1:=eqb fun idx=>by
   rw [Nat.testBit_two_pow_sub_one];by_cases hi:idx<P.length*Q.length
   · simp only [hi,dt];cases hb:m.testBit idx;exact False.elim (h ⟨idx,hi,hb⟩);rfl
   · simp only [hi,df];exact z1 (Nat.lt_of_lt_of_le hlt (pl (by omega)))
  rw [heq,Nat.beq_refl] at hne;cases hne
 obtain ⟨d,hd,tb⟩:=hex
 have qp:0<Q.length:=Classical.byContradiction fun h=>by have:Q.length=0:=(by omega);rw [this,Nat.mul_zero] at hd;omega
 have hi:d/Q.length<P.length:=Nat.div_lt_of_lt_mul (Nat.mul_comm P.length Q.length▸hd)
 have hj:d%Q.length<Q.length:=Nat.mod_lt d qp
 have pi:=ae.mp hP P[d/Q.length] (getElem_mem hi);have qj:=ae.mp hQ Q[d%Q.length] (getElem_mem hj);simp only [ba,bl,bn] at pi qj
 intro _ _ run;obtain ⟨v,hv,ne⟩:=k5 run (r:=⟨P[d/Q.length],pi.1⟩) (s:=⟨Q[d%Q.length],qj.1⟩) (by rw [n1,n1,pi.2,qj.2];decide)
 obtain ⟨x,hx,rfl⟩:=mm.mp hv;apply ne;rw [n1,n1];exact hcov _ _ hi hj x hx ((Nat.mul_comm _ _▸Nat.div_add_mod d Q.length).symm▸tb)
def aa7:Nat->L t->L t->L (L t) | _,a,[]=>bif a.isEmpty then [] else [a.reverse] | 0,a,x::xs=>a.reverse::aa7 15 [x] xs | n+1,a,x::xs=>aa7 n (x::a) xs
def toC16 (l:L t):L (L t):=aa7 16 [] l
def aa8 (cs:L (L t)) (i:Nat):Option t:=match p5 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa9 {l:L t} {i:Nat} {x:t} (h:aa8 (toC16 l) i=some x):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 unfold aa8 at h;cases hb:p5 (toC16 l) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;rcases gm (p6 hb) (p6 h) with hm | hm;cases hm;exact hm
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L LN)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,n1,nl,cs,ps,nx):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa8 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else match hs with | h::hs'=>if ab0 c (p++q) a b z u v h then some hs' else none | []=>none
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (p q hs:LN):Option LN:=
 let m:=Nat.lor kR kz
 ab2 c rl p q a b z false false m (ab2 c rl p q a b z false true (Nat.lor m kb) (ab2 c rl p q a b z true false (Nat.lor m ka) (ab2 c rl p q a b z true true (Nat.lor m (Nat.lor ka kb)) (some hs))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (p q:LN):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some hs else ab3 c rl a b z ka kb kR kz p q hs
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q hs:LN):Option LN:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) p q (some hs)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) p q h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) p q h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) p q h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | y::bs,_::q,_::sfs,pk,hs=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q hs with | none=>none | some hs'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | x::as,_::q,_::sfs,pk,hs=>
  match ab5 c rl s x p as q sfs pk hs with | none=>none | some hs'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 hs
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0 c T bm pn rm P Q ss hs'
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L LN)) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC16 nx)
def ac2 (P Q:LN) (x:N4):Prop:=x.2.1<2^(P.length*Q.length)/\x.2.2.1<2^(P.length*Q.length)/\x.2.2.2<2^(P.length*Q.length)/\x.1<2^64/\∀ i j (_ :i<P.length) (_ :j<Q.length),x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i]/\x.2.2.1.testBit (i*Q.length+j)=x.1.testBit Q[j]/\x.2.2.2.testBit (i*Q.length+j)=(x.1.testBit P[i]!=x.1.testBit Q[j])
def ac3 (P Q:LN) (m:Nat) (l:LN):Prop:=m<2^(P.length*Q.length)/\∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]
theorem ac4 {P Q m1 m2 l1 l2} (h1:ac3 P Q m1 l1) (h2:ac3 P Q m2 l2):ac3 P Q (Nat.lor m1 m2) (l1++l2):=
 ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>by rw [n3,Bool.or_eq_false_iff] at hm;exact (ma.mp hw).elim (h1.2 i j hi hj w · hm.1) (h2.2 i j hi hj w · hm.2)⟩
theorem ac5 {P Q x} (hx:ac2 P Q x):ac3 P Q x.2.2.2 [x.1]:=
 ⟨hx.2.2.1,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;have hb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at hb;revert hb;cases x.1.testBit P[i]<;>cases x.1.testBit Q[j]<;>decide⟩
theorem ac6 {P Q pk p} {x:N4} (hx:ac2 P Q x) (hk:ac3 P Q pk p):ac3 P Q (Nat.lor pk x.2.2.2) (x.1::p):=by
 have c:=ac4 (ac5 hx) hk;rwa [show Nat.lor x.2.2.2 pk=Nat.lor pk x.2.2.2 from Nat.or_comm ..] at c
theorem ac7 (P Q:LN):∀ (ws:L N4),(∀ x ∈ ws,ac2 P Q x)->ac3 P Q ((ab1 ws).headD 0) (ws.map Prod.fst)
 | [],_=>⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
 | x::xs,hxs=>by
  have ih:=ac7 P Q xs fun y hy=>hxs y (.tail _ hy);have hx:=ac5 (hxs x (.head _))
  unfold ab1;cases hs:ab1 xs with
  | nil=>rw [hs,headD_nil] at ih;have lz:Nat.lor x.2.2.2 0=x.2.2.2:=eqb fun i=>(by rw [n3,bz,bof]);rw [headD_cons,mp,<-lz,<-singleton_append];exact ac4 hx ih
  | cons=>rw [hs,headD_cons] at ih;simpa only [headD_cons,mp,singleton_append] using ac4 hx ih
theorem ab2x {c rl p q a b z u v m o r} (h:ab2 c rl p q a b z u v m o=some r):∃ hs,o=some hs/\ab2 c rl p q a b z u v m (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz p q o r} (h:k7b_1 c rl s a b z ka kb kR kz p q o=some r):∃ hs,o=some hs/\k7b_1 c rl s a b z ka kb kR kz p q (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0 q1 at h;dsimp only at h
 cases e1:Nat.blt hi t.cuts.length
 · rw [e1,bcf] at h;cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
   · rw [e2,bcf] at h
     cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1] at h;cases h
     | some l=>cases hn1:aa8 (toC16 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
       | none=>rw [hp1,hn1] at h;cases h
       | some sn=>
        rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
        have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
        have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
        rw [<-p2];apply x7 l sy
        have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
         have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
         exact hg _ (p2 ..▸nk)
        exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp (ha x hx);exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa9 hn1))
   · rw [e2,bct] at h;cases h
 · rw [e1,bct] at h;cases hg:aa8 (toC16 t.cuts) hi with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;exact v0 (ht'.1 ct (aa9 hg)) h
theorem ad2 {R T t k nx s x y kR o u v p q hs ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q hs=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m hs' hs'' ex},ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl p q a b z u v m (some hs')=some hs''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m hs' hs'' ex hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    cases hs' with | nil=>cases br | cons hi _=>dsimp only at br;cases ok:ab0 C pq a b z u v hi;rw [ok] at br;cases br;exact ad0 ht hn nk ok
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {hs1 hs2},uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) p q (some hs1)=some hs2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz hs1 hs2 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp hs';exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨_,g3,c4⟩:=ab2x h4;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,_,c1⟩:=ab2x g1
  cases u<;>cases v
  · exact cbr (ac4 hkR kz) (ep false false) c4
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨_,g3,r4⟩:=ab4x hpk;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,_,r1⟩:=ab4x g1
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {c:q0} {rl:Nat} {s P Q:LN} {x:N4}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 c rl s x p ws ww (ab1 ws) pk hs=some ho->∀ w ∈ ws,ac9 c rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hw;cases hw
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo w hw;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases pe:ab4 c rl s x hd (Nat.lor pk sf) p q hs with | none=>rw [pe] at hgo;cases hgo | some hs1=>
     rw [pe] at hgo;dsimp only at hgo
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,hs,hs1,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) w hw
       exact ⟨a,b,k,h1,h2,p'.trans (by rw [mp];exact perm_middle.symm),k',e'⟩
theorem ad4 {c:q0} {rl:Nat} {s P Q:LN}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 c rl s p ws ww (ab1 ws) pk hs=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 c rl s P Q (p++ws.map Prod.fst) x y\/ac8 c rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases bk0:ab5 c rl s hd p tl q (sf::sfs) pk hs with | none=>rw [bk0] at hgo;cases hgo | some hs1=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 c rl s hd p tl q (ab1 tl) pk hs=some hs1:=st▸bk0
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk y hy';exact .inl ⟨a,b,k,h1,h2,(Perm.cons x.1 p').trans hm,k',e'⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk x hx';exact .inr ⟨a,b,k,h1,h2,(Perm.cons y.1 p').trans hm,k',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩) (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (h:ab8 (q1 t k nx) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=an.mpr ⟨x,hx,Nat.beq_refl x⟩;rw [pr.2] at this;cases this
   let N:=t.xts.length;let wi:=s.map (ab7 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) (z7 N t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have fst:wi.map Prod.fst=s:=by rw [map_map];exact (map_congr_left fun _ _=>rfl).trans (map_id s)
   have hwi:∀ x ∈ wi,ac2 t.mts t.xts x:=fun x hx=>by
    obtain ⟨w,hw,rfl⟩:=mm.mp hx;unfold ab7
    have hu:=aa1 N w t.mts;have q1:aa0 1 2 w (t.xts.map (Nat.pow 2))<2^N:=by simpa only [Nat.mul_one] using aa1 1 w t.xts
    have hv:=z8 N t.mts.length _ q1
    refine ⟨hu,hv,Nat.xor_lt_two_pow hu hv,lt w hw,fun i j hi hj=>?_⟩
    have eu:=aa2 N w t.mts i j hi hj
    have ev:(Nat.mul (aa0 1 2 w (t.xts.map (Nat.pow 2))) (z7 N t.mts.length)).testBit (i*N+j)=w.testBit t.xts[j]:=by rw [z9 N t.mts.length _ q1 i j hi hj];simpa only [Nat.mul_one,Nat.add_zero] using aa2 1 w t.xts j 0 hj Nat.zero_lt_one
    exact ⟨eu,ev,by rw [n4,eu,ev]⟩
   intro k' hk run;cases k' with
   | zero=>exact Tm (run.1.mem_iff.mpr (.head _))
   | succ k'=>
    obtain ⟨a',b',r',d,u,v,hd,hp,_,_,_,fr,_,_,_,tl⟩:=run
    have hpr:=b9 tl _ (.head _);have hl:(a8 d a' b'::b2 u a' (b2 v b' r')).length<=k+1:=Nat.le_trans (c0 tl) (by omega)
    obtain ⟨a,ha,rfl⟩:=mm.mp (hp.mem_iff.mp (.head _));obtain ⟨c,hc,rfl⟩:=mm.mp (hp.mem_iff.mp (.tail _ (.head _)))
    have ac:a≠c:=fun e=>(nc.mp (hp.nodup_iff.mpr ndW)).1 (e▸.head _)
    rw [<-fst] at ha hc;obtain ⟨xa,hxa,ea⟩:=mm.mp ha;obtain ⟨xc,hxc,ec⟩:=mm.mp hc
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hpk) k' (by omega) tl
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 hs ho fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC16 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 at h;rw [bta] at h
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ad9s:Nat->Nat->LN->LN | 0,w,r=>w::r | k+1,w,r=>Nat.mod w 16::ad9s k (Nat.div w 16) r
def ad9:LN->LN | []=>[] | w::ws=>ad9s 15 w (ad9 ws)
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def ae1n:Nat->Nat->LN->Option (Nat×LN) | 0,a,r=>some (a,r) | k+1,a,x::r=>ae1n k (Nat.add x (Nat.mul 16 a)) r | _,_,[]=>none
def ae1 (pl:L LN) (pv:Nat):Nat->LN->LN->LN
 | 0,_,a=>a.reverse | _+1,[],a=>a.reverse
 | n+1,b::bs,a=>
  if Nat.blt b 11 then let h:=ad8 pl b;ae1 pl h n bs (h::a)
  else if Nat.blt b 14 then match bs with | x::r=>let h:=ad8 pl (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x));ae1 pl h n r (h::a) | []=>a.reverse
  else if Nat.beq b 14 then match bs with | r::rs=>if Nat.beq r 15 then match rs with | r0::r1::r2=>ae1 pl pv n r2 (ae0 pv (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) a) | _=>a.reverse else ae1 pl pv n rs (ae0 pv (Nat.add r 2) a) | []=>a.reverse
  else match bs with
  | c::rs=>
   if Nat.blt c 13 then match rs with | b2::r2=>let h:=ad8 pl (Nat.add 59 (Nat.add (Nat.mul 16 c) b2));ae1 pl h n r2 (h::a) | []=>a.reverse
   else match ae1n (if Nat.beq c 13 then 3 else if Nat.beq c 14 then 4 else 6) 0 rs with | some (h,r2)=>ae1 pl h n r2 (h::a) | none=>a.reverse
  | []=>a.reverse
def decHints (pl:L LN) (tk:Nat) (ws:LN):LN:=ae1 pl 0 tk (ad9 ws) []
def fOf (T:Nat) (x:Fin 6->B):B:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ae2 (T:Nat):Nat:=if T.testBit 0 then T^^^m5 else T
def ae3:L a3:=o1 [0,1,2,3,4,5]
def ae4 (r:a4) (i:Fin 6):B:=c1 r (ae3.getD i.val a5)
theorem ae5:∀ p:a4,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=fun p=>by
 unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 have hb:∀ k:Nat,(if p.val.testBit k=true then 2^k else 0)=(p.val/2^k%2)*2^k:=fun k=>by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases m2o (p.val/2^k) with h | h<;>rw [h];simp only [bne_self_eq_false,bf,↓reduceIte,Nat.zero_mul];exact (Nat.one_mul _).symm
 simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,hb];have:=p.isLt;omega
theorem ae7 (T:Nat) (r:a4):c1 r (m4 T)=fOf T (ae4 r):=by
 have eq:ae4 r=fun i:Fin 6=>r.val.testBit i.val:=funext ((by decide+kernel:∀ (r:a4) (i:Fin 6),ae4 r i=r.val.testBit i.val) r)
 rw [n1];unfold fOf;rw [eq,ae5 r]
theorem ae8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:a4):c1 r ((d8 C.gates ae3).getD i a5)=(C.wires (ofFn (ae4 r))).getD i false:=by
 have hs:ofFn (ae4 r)=ae3.map (c1 r):=by change ofFn (c1 r ∘ fun i:Fin 6=>ae3.getD i.val a5)=_;rw [<-map_ofFn];rfl
 rw [<-f2,f4 _ _ _ (fun g hg=>(h g hg).1),hs];rfl
def ae9 (b0 b1 b2 b3 b4 b5:B):a4:=⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0)+(bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem af0:∀ (b0 b1 b2 b3 b4 b5:B) (i:Fin 6),ae4 (ae9 b0 b1 b2 b3 b4 b5) i=(match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by decide+kernel
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C) (heq:((d8 C.gates ae3).getD C.output a5==m4 T)=true):∀ x:Fin 6->B,C.eval (ofFn x)=fOf T x:=fun x=>by
 have hs:ae4 (ae9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=funext fun i=>by rw [af0];match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
 rw [<-hs];change (C.wires (ofFn (ae4 _))).getD C.output false=_;rw [<-ae8 C h C.output _,eq_of_beq heq,ae7]
def af1 (a b:L B):Prop:=a.length=b.length/\∀ i,a.getD i false=true->b.getD i false=true
def af2 (w:L B) (g:Gate):L B:=w++[g.op.eval (g.inputs.map (w.getD · false))]
theorem af3 {a b:L B} {u v:B} (h:af1 a b) (hv:u=true->v=true):af1 (a++[u]) (b++[v]):=
 ⟨by simp only [length_append,lc,length_nil,h.1],fun i hi=>by
  simp only [gd] at hi ⊢;by_cases hl:i<a.length
  · rw [getElem?_append_left hl] at hi;rw [getElem?_append_left (h.1▸hl)];exact h.2 i (by simpa only [gd] using hi)
  · rw [getElem?_append_right (Nat.le_of_not_lt hl)] at hi;rw [getElem?_append_right (h.1▸Nat.le_of_not_lt hl),<-h.1];cases e:i - a.length with | zero=>rw [e] at hi;exact hv hi | succ=>rw [e] at hi;cases hi⟩
theorem af4 {a b:L B} {g:Gate} (hg:G3 g) (hn:e8 g=false) (h:af1 a b):af1 (af2 a g) (af2 b g):=af3 h fun hv=>by
 simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
 rcases hg with e | e | e<;>rw [e] at hv ⊢
 · simp only [GateOp.eval,ae,mm,id_eq] at hv ⊢;rintro _ ⟨i,hi,rfl⟩;exact h.2 i (hv _ ⟨i,hi,rfl⟩)
 · simp only [GateOp.eval,an,mm,id_eq] at hv ⊢;obtain ⟨_,⟨i,hi,rfl⟩,h1⟩:=hv;exact ⟨_,⟨i,hi,rfl⟩,h.2 i h1⟩
 · simp only [e8,e,Bool.true_eq_false] at hn
theorem af6 (qs:L Gate) (lq:∀ q ∈ qs,G3 q) (h0:qs.countP e8=0):∀ x y,af1 x y->af1 (qs.foldl af2 x) (qs.foldl af2 y):=by
 induction qs with
 | nil=>exact fun _ _ h=>h
 | cons q _ ih=>intro x y h;have hn:e8 q=false:=Bool.eq_false_iff.mpr (countP_eq_zero.mp h0 q (.head _));exact ih (fun r hr=>lq r (.tail _ hr)) (by rw [countP_cons,hn] at h0;exact h0) _ _ (af4 (lq q (.head _)) hn h)
theorem af5 (gs:L Gate) (lg:∀ g ∈ gs,G3 g) (hc:gs.countP e8<=1):
  ∀ a0 a1 a2 a3,af1 a0 a1->af1 a1 a2->af1 a2 a3->af1 (gs.foldl af2 a0) (gs.foldl af2 a1)\/af1 (gs.foldl af2 a2) (gs.foldl af2 a3):=by
 induction gs with
 | nil=>exact fun _ _ _ _ h _ _=>.inl h
 | cons g gs ih=>
  intro a0 a1 a2 a3 h01 h12 h23;have g0:=lg g (.head _);have lt:=fun q hq=>lg q (.tail _ hq)
  cases hn:e8 g
  · exact ih lt (by rw [countP_cons,hn] at hc;exact hc) _ _ _ _ (af4 g0 hn h01) (af4 g0 hn h12) (af4 g0 hn h23)
  · have hz:gs.countP e8=0:=by rw [countP_cons,hn] at hc;simp only [↓reduceIte] at hc;omega
    have e:g.op=GateOp.not:=by cases ho:g.op<;>simp only [e8,ho] at hn<;>first | rfl | cases hn
    cases v1:g.op.eval (g.inputs.map (a1.getD · false))
    · right;refine af6 gs lt hz _ _ (af3 h23 fun v2=>False.elim ?_)
      rw [e] at v1 v2;cases hin:g.inputs with | nil=>rw [hin] at v1;cases v1 | cons i _=>simp only [hin,mp,headD_cons,GateOp.eval,bn,Bool.not_eq_false'] at v1 v2;rw [h12.2 i v1] at v2;cases v2
    · exact .inl (af6 gs lt hz _ _ (af3 h01 fun _=>v1))
theorem g6 (gs:L Gate) (w:L a3) (lg:∀ g ∈ gs,F2 g) {rt p bk} (hp:g4 rt p bk) (hw:∀ v ∈ w,g2 bk (h8 v)):
  ∃ q bk',q<=p+gs.countP (!e8 ·)/\g4 rt q bk'/\∀ v ∈ d8 gs w,g2 bk' (h8 v):=by
 induction gs generalizing w p bk with
 | nil=>exact ⟨p,bk,Nat.le_add_right ..,hp,hw⟩
 | cons g gs ih=>
  have gg:∀ i,g2 bk (h8 (w.getD i a5)):=fun i=>by rw [gd];cases h:w[i]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact hw a (mem_of_getElem? h)
  have st:∃ q0 b0,q0<=p+(if e8 g then 0 else 1)/\g4 rt q0 b0/\g2 b0 (h8 (d7 w g))/\∀ v,g2 bk v->g2 b0 v:=by
   obtain ⟨o,l⟩:=g;obtain ⟨ho,hl⟩:=lg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at ho
   have pr (d:B):∃ q0 b0,q0<=p+1/\g4 rt q0 b0/\g2 b0 (h8 ((l.map (w.getD · a5)).foldr (d4 d) (if d then a5 else a6)))/\∀ v,g2 bk v->g2 b0 v:=by
    have un (v:a3):d4 d v (if d then a5 else a6)=v:=c6 fun i=>by cases d<;>simp only [bf,if_,it_,d5,c3,c2,bat,bof]
    match l with
    | []=>exact ⟨p,bk,by omega,hp,.inr (.inl ⟨!d,funext fun i=>by cases d;exact c3 i;exact c2 i⟩),fun _ h=>h⟩
    | [i]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p,bk,by omega,hp,gg i,fun _ h=>h⟩
    | [i,j]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p+1,_,Nat.le_refl _,⟨d,bk,_,_,hp,gg i,gg j,rfl⟩,by rw [show h8 (d4 d (w.getD i a5) (w.getD j a5))=f7 d (h8 (w.getD i a5)) (h8 (w.getD j a5)) from funext fun r=>by simp only [h8,d5,f7];cases d<;>rfl];exact .inl (.head _),fun _=>h3 _⟩
    | _::_::_::_=>simp only [lc] at hl;omega
   rcases ho with rfl | rfl | rfl;exact pr false;exact pr true
   refine ⟨p,bk,Nat.le_refl _,hp,?_,fun _ h=>h⟩
   cases l with | nil=>exact .inr (.inl ⟨true,funext fun i=>by change c1 i (a7 a5)=true;rw [c4,c2];rfl⟩) | cons i _=>rw [show h8 (d7 w ⟨.not,i::_⟩)=f6 (h8 (w.getD i a5)) from funext fun r=>c4 r _];exact h1 (gg i)
  obtain ⟨q0,b0,hq0,hp0,hz,inc⟩:=st
  obtain ⟨q,bk',hq,hp',fin⟩:=ih (w++[d7 w g]) (fun a ha=>lg a (.tail _ ha)) hp0 fun v hv=>(ma.mp hv).elim (fun h=>inc _ (hw v h)) (ms.mp ·▸hz)
  exact ⟨q,bk',by rw [countP_cons];cases hn:e8 g<;>simp only [hn,bnt,bnf,bf,it_,if_] at hq0 ⊢<;>omega,hp',fin⟩
def af9 (T p0 p1 p2 p3:Nat):B:=Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64&&Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2&&T.testBit p0&& !(T.testBit p1)&&T.testBit p2&& !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ae2 T) Tp=true) (hnm:af9 T p0 p1 p2 p3=true) (_ :baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 2)) {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V):False:=by
 have teq:(if T.testBit 0 then T^^^m5 else T)=Tp:=be hTp
 simp only [af9,ba,bl,bn] at hnm
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
 obtain ⟨C,lg,hs,cor⟩:=h;change C.gates.length<=t at hs
 have lei:∀ (p q:Nat),Nat.beq (Nat.land p q) p=true->af1 (ofFn fun j:Fin 6=>p.testBit j) (ofFn fun j:Fin 6=>q.testBit j):=fun p q hle=>
  ⟨by simp only [length_ofFn],fun i hi=>by simp only [gd,List.getElem?_ofFn] at hi ⊢;split at hi;rename_i hl;simp only [hl,↓reduceDIte,Option.getD_some] at hi ⊢;have he:=congrArg (·.testBit i) (be hle);rw [n2,hi,bta] at he;exact he;cases hi⟩
 have n2c:2<=C.gates.countP e8:=Classical.byContradiction fun h2=>by
  have eb:∀ p (hp:p<64),(C.gates.foldl af2 (ofFn fun i:Fin 6=>p.testBit i)).getD C.output false=T.testBit p:=fun p hp=>by change C.eval _ =_;rw [cor];unfold fOf;have:=ae5 ⟨p,hp⟩;simp only at this;rw [this]
  rcases af5 C.gates (fun g hg=>(lg g hg).1) (by omega) _ _ _ _ (lei p0 p1 h01) (lei p1 p2 h12) (lei p2 p3 h23) with hm | hm
  · have h1:=hm.2 C.output ((eb p0 hp0).trans ht0);rw [eb p1 hp1,ht1] at h1;cases h1
  · have h1:=hm.2 C.output ((eb p2 hp2).trans ht2);rw [eb p3 hp3,ht3] at h1;cases h1
 have sm:∀ gs:L Gate,gs.countP e8+gs.countP (!e8 ·)=gs.length:=fun gs=>by induction gs with | nil=>rfl | cons g _ ih=>rw [countP_cons,countP_cons];cases e8 g<;>simp only [bf,bnf,bnt,it_,if_,lc]<;>omega
 have hsp:=sm C.gates;have g0':g4 (ae3.map h8) 0 (ae3.map h8):=rfl
 obtain ⟨q,bk,hq,bt,all⟩:=g6 C.gates ae3 lg g0' fun v hv=>.inl (m3m hv)
 have hT:g2 bk (h8 (m4 T)):=by
  rw [<-show (d8 C.gates ae3).getD C.output a5=m4 T from BitVec.eq_of_getLsbD_eq fun j hj=>(ae8 C lg C.output ⟨j,hj⟩).trans ((cor (ae4 ⟨j,hj⟩)).trans (ae7 T ⟨j,hj⟩).symm),gd]
  cases h:(d8 C.gates ae3)[C.output]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact all a (mem_of_getElem? h)
 have hit:g2 bk (h8 (m4 Tp)):=by
  rw [<-teq];cases hb0:T.testBit 0
  · exact hT
  · rw [show h8 (m4 (if true=true then T^^^m5 else T))=f6 (h8 (m4 T)) from funext fun r=>by change c1 r (m4 (T^^^m5))= !(c1 r (m4 T));rw [n1,n1,Nat.testBit_xor,show m5.testBit r.val=true by revert r;decide+kernel];cases T.testBit r.val<;>rfl];exact h1 hT
 have:=hf rfl q bk bt hit;omega
def rdK (tab:L LN):Nat->LN->LN->LN×LN
 | 0,bs,a=>(a.reverse,bs) | _+1,[],a=>(a.reverse,[])
 | n+1,b::bs,a=>
  if Nat.blt b 9 then rdK tab n bs (ad8 tab b::a)
  else if Nat.blt b 13 then match bs with | x::r=>rdK tab n r (ad8 tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x))::a) | []=>(a.reverse,[])
  else if Nat.blt b 15 then match bs with | x::y::r=>rdK tab n r (ad8 tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y)))::a) | _=>(a.reverse,[])
  else match bs with | x::y::z::r=>rdK tab n r (ad8 tab (Nat.add 585 (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z))::a) | _=>(a.reverse,[])
def goS (tab:L LN):Nat->LN->L LN->L LN | 0,_,a=>a.reverse | _+1,[],a=>a.reverse | n+1,m::bs,a=>match rdK tab m bs [] with | (st,r)=>goS tab n r (st::a)
def decS (tab:L LN) (n:Nat) (ws:LN):L LN:=goS tab n (ad9 ws) []
end
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [258]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (51,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(51,3,[0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 2 5 32 33 1023 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := decS s1_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2170205185142300190
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (85,3,[1,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(85,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,16]
def s2_QM : List Nat := [1,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 15 3 4 16 273 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := decS s2_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [736]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 3 4 16 273 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := decS s3_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 4485090715960753726
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (85,3,[1,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(85,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32]
def s4_QM : List Nat := [1,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := decS s4_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [480]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 7668058320836127338
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (204,3,[0,2],false) := mkSlice (w := 2) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(204,3,[0,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64]
def s5_QM : List Nat := [1,4,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 15 3 4 16 273 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := decS s5_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [736]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 7957419012188434030
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (240,3,[0,1],false) := mkSlice (w := 4) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(240,3,[0,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64]
def s6_QM : List Nat := [1,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := decS s6_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [480]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 9114861777597660798
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32,64]
def s7_QM : List Nat := [1,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 6 2 4 1365 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0x8a8a8a8a8a8a8a8a,0x8c8c8c8c8c8c8c8c,0xa2a2a2a2a2a2a2a2,0xb0b0b0b0b0b0b0b0,0xc4c4c4c4c4c4c4c4,0xd0d0d0d0d0d0d0d0,0xf2f2f2f2f2f2f2f2],[0xf4f4f4f4f4f4f4f4,0xcececececececece,0xdcdcdcdcdcdcdcdc,0xaeaeaeaeaeaeaeae,0xbabababababababa,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0x2222222222222222,0x3030303030303030,0x4444444444444444,0x5050505050505050]]
def s7_P : List (List Nat) := [[0,3,6,11,7,4,9,8,1,10,5,2,13,14,12]]
def s7_d_2 : List (List Nat) := decS s7_W 15 [0x5302193010930433,0x8723139230129361,0x3691235912304923,0x9309923089237912,28913690]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 15 = s7_d_2.length := by decide +kernel
def s7_d_3 : List (List Nat) := decS s7_W 12 [0x2e94012d94012c94,0xa40120a4012f9401,0x2401254012340121,0x1246012404124017,128]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 15) (nx := s7_x_2) (decHints s7_P 18 [0xb3ba982b7651b43,2163216]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 12 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := decS s7_W 1 [291]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 12) (nx := s7_x_3) (decHints s7_P 12 [0x1837a09450b62]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 12442509728149187756
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5],[0,1,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32]
def s8_QM : List Nat := [1,2,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 3 3 8 73 511 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := decS s8_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 13599952493558414524
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (85,3,[1,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(85,3,[1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,32,128]
def s9_QM : List Nat := [1,2,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := decS s9_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [480]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 13744632839234567870
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (85,3,[1,2],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(85,3,[1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,4,7],[0,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,16,128]
def s10_QM : List Nat := [1,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 3 4 2 4 85 255 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := decS s10_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [480]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 16782920098433788136
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,6],[1,2,4])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,64]
def s11_QM : List Nat := [2,4,16]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 3 3 8 73 511 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := decS s11_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 569151087465334758
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (255,4,[2,0,1],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (15,3,[0,1],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (21845,3,[1,3,2],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (43690,3,[3,1,2],true) := mkSlice (w := 1) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (52428,3,[3,0,2],true) := mkSlice (w := 2) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceD := [(3855,4,[3,0,1],false),(255,4,[2,0,1],false),(15,3,[0,1],false),(21845,3,[1,3,2],false),(43690,3,[3,1,2],true),(13107,3,[0,3,2],false),(52428,3,[3,0,2],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[]),(4,[]),(5,[]),(6,[]),(1,[(3,0,1)]),(1,[(3,0,2)]),(0,[(1,0,1)]),(0,[(1,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,5,6,7,8,9,10],[0,3,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,32,64,128,256,512,1024]
def s12_QM : List Nat := [1,8,16,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 11 11 255 8 8 256 72340172838076673 18446744073709551615 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0x4444444444444444,0x2222222222222222,0xee00ee00ee00ee,0xf0a0f0a0f0a0f0a,0xff0aff0aff0aff0a,0xf0c0f0c0f0c0f0c,0xff0cff0cff0cff0c,0xf8f8f8f8f8f8f8f8,0xaa00aa00aa00aa,0xcc00cc00cc00cc],[0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xffaaffaaffaaffaa,0xf080f080f080f08,0xff0eff0eff0eff0e,0xe0e0e0e0e0e0e0e,0xf2f2f2f2f2f2f2f2,0xf4f4f4f4f4f4f4f4,0xff22ff22ff22ff22,0xff44ff44ff44ff44,0xff88ff88ff88ff88]]
def s12_P : List (List Nat) := [[0,1,2,3,4,5,6,11,14,15,13,16,12,19,20,22],[21,23,17,18,7,8,9,10,30,31,24,27,25,28,26,29]]
def s12_d_3 : List (List Nat) := decS s12_W 6 [0x32094132d9410484,0x4e90324393229419,84229]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 6 = s12_d_3.length := by decide +kernel
def s12_d_4 : List (List Nat) := decS s12_W 21 [0x8510276951036595,0x5289510537951032,0x41320941032f9510,0x265199037513229,0x910345b9102451a9,0x32510a032510544c,0x10325149032511a0,0x4a103253a103252a,0x390324190324]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 6) (nx := s12_x_3) (decHints s12_P 24 [0xb4044ab89ba29007,0x8cbabb1b10b7400]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 21 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decS s12_W 12 [0x9510326951032595,0x3275103289510327,0x2510324510326510,0x9032519903251053,0xb910325c9103251a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 21) (nx := s12_x_4) (decHints s12_P 256 [0x3370201331506022,0x2513312204402202,0x5060112252331b5,0x1101082233db3021,0xb352151104403133,0x31331151592233e,0xe0200c210fb140e,0x141c100441b602b5,0xe053b745040242c2,0x6b50204c2103c140,0x1e406b5055b04b00,0xb42a4210b4196008,0x2016445330e10112,0xe151140403b6233,0x223344b23325133,0x43131313264450e2,0x52233404065b027b,0x528b631313131e2]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 12 = s12_d_5.length := by decide +kernel
def s12_d_6 : List (List Nat) := decS s12_W 1 [66340]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 12) (nx := s12_x_5) (decHints s12_P 24 [0x75b21a2b10b98b7b,0x213121b4b2183b12]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 623758066183571624
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,12,13,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,128,2048]
def s13_QM : List Nat := [1,2,4,16,64,4096,8192,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 255 4 8 256 16843009 4294967295 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := decS s13_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 1710831013656926142
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (3855,5,[0,1,3],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (21845,4,[3,1,2],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (255,4,[0,1,2],false) := mkSlice (w := 0) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (65280,4,[0,1,2],true) := mkSlice (w := 8) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (85,3,[1,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (52428,3,[3,2,0],true) := mkSlice (w := 2) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s14_B s8_B s8_L (by decide +kernel)
def s14_Z : List SliceD := [(13107,5,[0,2,3],false),(3855,5,[0,1,3],false),(21845,4,[3,1,2],false),(255,4,[0,1,2],false),(65280,4,[0,1,2],true),(85,3,[1,2],false),(52428,3,[3,2,0],true),(61680,3,[3,1,0],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(3,[]),(1,[]),(4,[]),(5,[]),(6,[]),(7,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,2)]),(0,[(3,0,1)]),(1,[(2,0,2)]),(0,[(1,0,2)]),(1,[(1,1,2)]),(0,[(1,1,2)]),(1,[(3,0,2)]),(1,[(0,0,2)]),(0,[(3,0,2),(2,1,3)]),(0,[(3,0,1),(2,2,3)]),(0,[(2,0,2),(2,1,3)]),(0,[(3,0,1),(1,2,3)]),(0,[(2,1,2)]),(2,[(1,0,1)]),(0,[(0,0,1)]),(0,[(0,1,2)]),(0,[(2,0,2),(1,1,3)]),(1,[(2,0,2),(1,1,3)]),(1,[(1,0,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,7,8,9,10,12],[0,6,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,128,256,512,1024,4096]
def s14_QM : List Nat := [1,64,2048,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 31 31 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xfcfcfcfcfcfcfcfc,0xaa00aa00aa00aa00,0xfafafafafafafafa,0xeeeeeeeeeeeeeeee,0x5454545454545454,0xaa00aa00aa00aa,0xcceecceecceeccee,0xf0faf0faf0faf0fa,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xafaeafaeafaeafae],[0xbbbabbbabbbabbba,0xf0c0f0c0f0c0f0c,0x3330333033303330,0xab00ab00ab00ab00,0xff54ff54ff54ff54,0x5544554455445544,0x5550555055505550,0xe0e0e0e0e0e0e0e,0x3232323232323232,0x5500550055005500,0xc0e0c0e0c0e0c0e,0x3032303230323032,0x54fc54fc54fc54fc,0xa8fca8fca8fca8fc,0xeee0eee0eee0eee0,0xfac8fac8fac8fac8],[0xfc54fc54fc54fc54,0xee00ee00ee00ee,0xfa00fa00fa00fa,0xfc00fc00fc00fc,0xa8a8a8a8a8a8a8a8,0xcececececececece,0xcfcccfcccfcccfcc,0xddccddccddccddcc,0xeecceecceecceecc,0xf2f2f2f2f2f2f2f2,0xf3f0f3f0f3f0f3f0,0xf5f0f5f0f5f0f5f0,0xfaf0faf0faf0faf0,0xfc00fc00fc00fc00,0xfefefefefefefefe,0xa0a0a0a0a0a0a0a],[0xf000f000f000f00,0x2222222222222222,0x3300330033003300]]
def s14_P : List (List Nat) := [[0,1,2,3,4,5,6,7,31,8,9,32,10,33,35,43],[38,11,40,41,12,50,48,49,13,37,36,42,39,14,47,15],[34,65,44,16,45,17,46,18,19,55,69,56,67,62,64,20],[21,22,23,24,25,26,27,28,29,68,57,66,51,52,58,59],[53,60,54,61,63,30]]
def s14_d_3 : List (List Nat) := decS s14_W 2 [0x107954106954]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 2 = s14_d_3.length := by decide +kernel
def s14_d_4 : List (List Nat) := decS s14_W 20 [0x5311921a53108095,0x95329022a5102589,0x28510a928510259,0x1023a53931085b91,0x53170d953610c953,0x925410a92531024a,0x5a02531079253106,0x37a102536a102531,0x346725b941025]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 24 [0x5d4d440e240b8276,0x1317d4416d10b28]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 20 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := decS s14_W 32 [0x317028a634102096,0x34102aa6361029a6,0x53102e9531702e96,0x9536102f96310289,0x28631029953102f,0x41020a6310285341,0x63102d953102c953,0x55341025634102ba,0x9025591025549102,0x1da02531ca025311,0x631fa02531ea0253,0x2559317026361702,0x102530b102532910,0x3b102532b102531b,0x493610263]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 20) (nx := s14_x_4) (decHints s14_P 489 [0x241b80bb4643716,0x648d274723064621,0x66100131130e6301,0x1077c09766972442,0x642b8c7311344122,0x1661331767103446,0x9c0a676a62442100,0xbac6133112214406,0x64bcb01331447643,0x23113133166db667,0x85b776622fb0e4eb,0x312210e426b0c262,0x57b6609d0e140377,0xe340322316614e45,0x31132e455758b050,0xc0603716ad0676db,0x42254421142249b1,0x223b4544233422b,0x1e461b61b001012e,0xe013130014413763,0x552442176155761,0x441227622520e505,0xb225241415531131,0x11e011037632266,0x21123763229b6001,0x3618b031617361ab,0x2c3032e0644bc427,0x4431e40061612c77,0x61616631311e03,0x65250501e5244255,0x435513311e241416,0x301e261617cc5243,0x6161dc73031e03,0xc4273617b02330e2,29763]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := decS s14_W 7 [0x39341026344b1026,0x2532902435b1025,0x341725311924346]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 20) (nx := s14_x_4) (decHints s14_P 84 [0x5445424c5b0264bd,0xcd9e02442670e6db,0x7033aab5e45c77,0x551011033711717,0x9ab115e460b6dd9e,0x1303303633660060,1361]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (s14_d_5_0 ++ s14_d_5_1)
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append s14_l_5_0 s14_l_5_1)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 39 = s14_d_5.length := by decide +kernel
def s14_d_6 : List (List Nat) := decS s14_W 13 [0xb531026b53102095,0x29b531028b531027,0x31025531020a5310,0x1025361025317025,0x4931025393102534,93524005]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 39) (nx := s14_x_5) (decHints s14_P 492 [0x111e0edab0011e0,0x400331e000ffd003,0x20e422c1b81b2be0,0x10f0100e3520e425,0x20e040e030310e0,0x51e31e00e300e31e,0x21200e252021e31e,0x31e51e32310e220f,0x1e21e3251e20e353,0xf030101e10e320e3,0xe120e040e030e030,0x21e55e15e00e100,0x240f23212100e252,0x1e21e50e152e130e,0x21243e20e124e125,0xe260f23210e250f,0x220050505051e03,0x1e05e2cc6b4b6b20,0x80f03010e070f01,0xc9b1e027e020030e,0xe2cb2e2bb22dc9b3,0x5090ec02e101e10,0xc63955e1fc110115,0x2540b462536fb3b6,0xe301e3a0ec0590d5,0xc71a0e31d3350502,0x30335a2d51c5b176,0xfc112542b472552e,0x6c60bc0e31d330e1,0x4e14b83d3c0c8b06,0x46290f1e34e13113,0x200505050502645c,0x42a0f4c3d4c2e200,0x3424425410e41424,0x52d51e10e05430e4,0x400e40420e4bb28c,0x434244221127e17c,0x3ac50d50e1eb430e,0x400e40420e4cb21e,0x410e41424421e39c,0xe323323e37b]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 13 = s14_d_6.length := by decide +kernel
def s14_d_7 : List (List Nat) := decS s14_W 1 [200740]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 13) (nx := s14_x_6) (decHints s14_P 24 [0x8beb30b1c315c5b1,0xb33b10c1317b1fb8,11060]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 1943895850660535034
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(13107,4,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,6,9,12],[0,2,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,64,512,4096]
def s15_QM : List Nat := [1,4,256,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 5 6 64 17043521 1073741823 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := decS s15_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1504]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 2016517502770355196
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (8738,3,[2,3],false) := mkSlice (w := 1) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (1285,3,[1,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s16_B s8_B s8_L (by decide +kernel)
def s16_Z : List SliceD := [(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(13107,4,[2,3,0],false),(3855,4,[0,1,3],false),(8738,3,[2,3],false),(1285,3,[1,3],false),(65280,3,[2,1,0],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(6,[]),(5,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12],[0,1,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,16,32,64,128,256,512,2048,4096]
def s16_QM : List Nat := [1,2,1024,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 7 7 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xf000f000f000f00,0xfcfcfcfcfcfcfcfc,0x3300330033003300,0x5500550055005500,0xaa00aa00aa00aa00,0x300030003000300,0xf0c0f0c0f0c0f0c,0x3330333033303330,0xcfcccfcccfcccfcc,0xf3f0f3f0f3f0f3f0,0xfc00fc00fc00fc00,0xffccffccffccffcc],[0xfff0fff0fff0fff0]]
def s16_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,11,12,10,13,14,15],[16]]
def s16_d_4 : List (List Nat) := decS s16_W 10 [0x3450217450213095,0x218650213195051,0x1350213295052365,0x9213504921350239,5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 6 [1061377]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 10 = s16_d_4.length := by decide +kernel
def s16_d_5 : List (List Nat) := decS s16_W 7 [0x2174021365021345,0x2135052135021840,0x7902135690]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 10) (nx := s16_x_4) (decHints s16_P 137 [0x9860e35273b20110,0x374b325011033533,0xe07e1225220b4a22,0x646419e086565e40,0x106043241e6a454,0x220b23230e246141,0x105045247555b93,0x221b3535250e2141,0xb252151010605663,0x335350e32]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 7 = s16_d_5.length := by decide +kernel
def s16_d_6 : List (List Nat) := decS s16_W 1 [8500]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 7) (nx := s16_x_5) (decHints s16_P 26 [0x291011b010101010,0x732b3820b232a]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 2229315832208432880
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(21845,4,[2,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[5,9,10,12],[0,1,2,3,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [32,512,1024,4096]
def s17_QM : List Nat := [1,2,4,8,256,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 4 8 256 16843009 4294967295 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := decS s17_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [1760]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 3381129012182789868
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(43690,5,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,6,9,10],[0,1,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,64,512,1024]
def s18_QM : List Nat := [1,2,16,256,4096,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 127 6 7 128 34630287489 4398046511103 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := decS s18_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [36832]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 3381691970726276846
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(61680,3,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,6,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,64,8192]
def s19_QM : List Nat := [1,16,256,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 4 5 32 33825 1048575 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := decS s19_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 3457691374097018876
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceD := [(43690,5,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,4,5,7,8,11,13],[0,1,12,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,16,32,128,256,2048,8192]
def s20_QM : List Nat := [1,2,4096,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 31 7 5 32 1108378657 34359738367 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := decS s20_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [53216]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 9845019008500271264
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,7,11],[0,1,3,4,6,10,12,13])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,128,2048]
def s21_QM : List Nat := [1,2,8,16,64,1024,4096,8192]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 255 3 8 256 65793 16777215 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := decS s21_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 10087091182199671804
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (4369,3,[2,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(3855,4,[0,1,3],false),(4369,3,[2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,4,5,8,11,15],[0,1,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,16,32,256,2048,32768]
def s22_QM : List Nat := [1,2,1024,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 4 4 63 7 6 64 69810262081 4398046511103 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P : List (List Nat) := [[0,1,2,3]]
def s22_d_5 : List (List Nat) := decS s22_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 15 [0xe20e121136e032e0,7697]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 12163282290579646668
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,11,13,15],[0,1,4,9,10,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,2048,8192,32768]
def s23_QM : List Nat := [1,2,16,512,1024,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 63 5 6 64 17043521 1073741823 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := decS s23_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 12304021926451391168
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s24_B s8_B s8_L (by decide +kernel)
def s24_Z : List SliceD := [(52428,3,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[6,7,11],[1,2,3,4,5,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [64,128,2048]
def s24_QM : List Nat := [2,4,8,16,32,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 3 6 64 4161 262143 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := decS s24_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 12451517064844979404
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s25_B s8_B s8_L (by decide +kernel)
def s25_Z : List SliceD := [(61680,3,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,6,10,11,13],[0,1,4,5,8,9,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,64,1024,2048,8192]
def s25_QM : List Nat := [1,2,16,32,256,512,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 127 6 7 128 34630287489 4398046511103 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := decS s25_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 12465028069888666876
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(21845,3,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,4,5,10],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,16,32,1024]
def s26_QM : List Nat := [1,2,256,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 31 5 5 32 1082401 33554431 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s26_P : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := decS s26_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 13613463498602101996
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s27_B s9_B s9_L (by decide +kernel)
def s27_Z : List SliceD := [(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,5,6,10,12,15],[0,1,4,8,9,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,32,64,1024,4096,32768]
def s27_QM : List Nat := [1,2,16,256,512,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 63 7 6 64 69810262081 4398046511103 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P : List (List Nat) := [[0,1,2]]
def s27_d_5 : List (List Nat) := decS s27_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 11 [0x3e11e21e13e016e0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 16764905425042204840
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s28_B s11_B s11_L (by decide +kernel)
def s28_Z : List SliceD := [(65280,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,5,13,14],[1,2,4,6,9,10,12])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,32,8192,16384]
def s28_QM : List Nat := [2,4,16,64,512,1024,4096]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 127 4 7 128 2113665 268435455 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := decS s28_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [992]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 16918030148870662856
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,10,12])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,64,128,512]
def s29_QM : List Nat := [1,2,4,16,32,1024,4096]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 127 4 7 128 2113665 268435455 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s29_P : List (List Nat) := []
def s29_d_3 : List (List Nat) := decS s29_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 243180962456794060
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1431655765,7,[2,1,4,3],false) := mkSlice (w := 0) s30_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (2863311530,7,[1,3,2,4],false) := mkSlice (w := 1) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (858993459,5,[3,0,4,2],false) := mkSlice (w := 0) s30_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (286331153,4,[3,4,2],false) := mkSlice (w := 0) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (808464432,4,[3,0,4],false) := mkSlice (w := 4) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (3435973836,4,[4,3,0,2],true) := mkSlice (w := 2) s30_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (16711935,4,[1,4,0,2],false) := mkSlice (w := 0) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (4294901760,4,[2,3,1,0],true) := mkSlice (w := 16) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (269488144,3,[3,4],false) := mkSlice (w := 4) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (1285,3,[1,3],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (1426085120,3,[4,1,2],true) := mkSlice (w := 8) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (15728880,3,[1,4,0],false) := mkSlice (w := 4) s30_B s3_B s3_L (by decide +kernel)
def s30_Z : List SliceD := [(1431655765,7,[2,1,4,3],false),(2863311530,7,[1,3,2,4],false),(858993459,5,[3,0,4,2],false),(286331153,4,[3,4,2],false),(808464432,4,[3,0,4],false),(3435973836,4,[4,3,0,2],true),(16711935,4,[1,4,0,2],false),(4294901760,4,[2,3,1,0],true),(269488144,3,[3,4],false),(1285,3,[1,3],false),(1426085120,3,[4,1,2],true),(15728880,3,[1,4,0],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(9,[]),(2,[]),(3,[]),(5,[]),(7,[]),(6,[]),(8,[]),(0,[]),(1,[]),(10,[]),(11,[]),(1,[(3,0,1)]),(1,[(1,1,3)]),(0,[(3,2,3)]),(0,[(3,1,3)]),(1,[(1,0,1)]),(0,[(1,1,2)]),(0,[(1,2,3)]),(0,[(1,1,3)]),(1,[(1,0,3)]),(1,[(1,1,3),(3,2,4)]),(1,[(0,2,3),(1,0,4)]),(1,[(2,0,2),(1,3,4)]),(1,[(1,0,3),(3,2,4)]),(1,[(1,0,3),(0,2,4)]),(2,[(0,2,3)]),(1,[(1,1,3),(0,2,4)]),(1,[(3,1,3),(1,0,4)]),(1,[(3,0,1),(1,3,4)]),(1,[(2,0,1)]),(1,[(2,1,3),(1,0,4)]),(0,[(3,2,3),(1,1,4)]),(1,[(0,0,1)]),(0,[(1,2,3),(3,1,4)]),(1,[(1,1,3),(3,0,4)]),(1,[(2,1,2),(1,3,4)]),(1,[(2,1,3)]),(1,[(3,0,1),(2,0,3)]),(1,[(3,1,3)]),(1,[(1,0,3),(3,1,4)]),(1,[(2,0,2)]),(1,[(2,1,2)]),(0,[(3,1,3),(1,2,4)]),(0,[(1,1,2),(3,1,3)]),(1,[(3,0,1),(1,0,3)]),(1,[(0,0,1),(1,0,3)]),(1,[(1,0,2)]),(1,[(0,1,3),(1,1,3),(3,4,5)]),(1,[(2,0,2),(1,0,3),(0,2,3)]),(1,[(0,1,2),(1,1,2),(3,4,5)]),(1,[(0,0,1),(1,0,1),(3,4,5)]),(1,[(0,2,3),(2,0,2),(1,3,5)]),(1,[(0,2,3),(2,1,2),(1,3,5)]),(1,[(1,0,1),(1,0,2),(0,1,5)]),(1,[(2,2,3)]),(0,[(1,1,3),(3,2,4)]),(1,[(1,0,1),(3,3,4)]),(1,[(2,0,2),(1,0,3)]),(1,[(0,2,3)]),(1,[(0,0,1),(1,0,1)]),(1,[(1,0,3),(0,2,3)]),(1,[(1,1,3),(0,2,3)]),(1,[(0,1,2),(1,0,4)]),(0,[(1,1,2),(0,3,4)]),(1,[(1,0,3),(0,1,4)]),(1,[(2,0,3)]),(1,[(1,1,2)]),(1,[(0,0,1),(1,0,1),(3,3,5)]),(2,[(2,2,3)]),(1,[(2,0,2),(0,2,3),(1,0,5)]),(1,[(2,1,2),(1,1,3),(0,2,3)]),(1,[(0,2,3),(1,1,3),(3,2,5)]),(1,[(1,0,3),(2,2,3)]),(1,[(1,1,3),(2,2,3)]),(1,[(1,0,2),(3,3,4)]),(1,[(2,0,1),(2,1,3)]),(1,[(2,1,3),(2,0,4)]),(1,[(1,1,2),(3,3,4)]),(1,[(2,0,1),(3,0,1)]),(1,[(1,0,2),(3,1,4)]),(1,[(2,0,2),(0,2,3)]),(1,[(1,0,1),(2,0,2)]),(1,[(0,2,3),(2,0,4)]),(1,[(0,1,2),(2,0,4)]),(1,[(2,1,2),(0,2,3)]),(1,[(2,1,2),(1,1,3)]),(1,[(0,2,3),(2,1,4)]),(1,[(3,0,1),(2,3,4)]),(1,[(1,0,1),(3,0,1)]),(1,[(0,0,2),(2,1,4)]),(1,[(0,0,1),(1,1,3)]),(1,[(3,1,3),(2,0,4)]),(1,[(3,0,3),(2,1,4)]),(1,[(1,1,3),(0,0,4)]),(1,[(2,2,3),(1,0,4)]),(1,[(2,1,2),(2,3,4)]),(1,[(2,0,2),(2,1,4)]),(1,[(2,0,2),(2,3,4)]),(1,[(1,0,2),(0,1,4)]),(1,[(2,0,3),(2,1,4)]),(1,[(2,0,3),(1,1,4)]),(1,[(2,0,2),(1,1,4)]),(1,[(3,0,3),(1,1,4)]),(1,[(0,0,2),(1,1,4)]),(1,[(0,1,3),(1,0,4)]),(1,[(0,2,3),(1,1,4)]),(1,[(2,0,1),(1,3,4)]),(1,[(0,0,1),(1,3,4)]),(1,[(1,0,1),(1,3,4)]),(1,[(1,0,1),(1,0,2)]),(1,[(1,0,2),(1,0,3)]),(1,[(3,1,2)]),(0,[(3,0,3)]),(1,[(3,2,3)]),(1,[(3,0,2)]),(1,[(3,0,3)]),(1,[(0,0,2)]),(1,[(0,0,3)]),(0,[(0,0,3)]),(1,[(0,1,2)]),(1,[(0,1,3)]),(1,[(1,2,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,6,7,8,9,12,13,14,15,16,17,18,19,20,22,24,25],[0,1,4,5,10,11,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,64,128,256,512,4096,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s30_QM : List Nat := [1,2,16,32,1024,2048,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 123 123 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xf0f00000f0f00000,0xffffccccffffcccc,0xffffff00ffffff00,0x3300330033003300,0xffccffccffccffcc,0xc0c0c0c0c0c0c0c,0xff00cc00ff00cc,0xcc00cc00cc00cc00,0xf0f00000f0f0,0xffcc0000ffcc,0xff000000ff00],[0xf300f300f300f300,0x3333330033333300,0xfcfcfcfcfcfcfcfc,0xf0f0f000f0f0f000,0xfc00fc00fc00fc00,0xfcfcccccfcfccccc,0xf0f0c0c0f0f0c0c0,0xf000f000f000f00,0xf0f0f000f0f0f00,0xffffffccffffffcc,0xffff0c0cffff0c0c,0xcc00cc00cc00cc,0xff000000ff0000,0xff000000ff000000,0xf0f0c0c0f0f0c0c,0xccffccccccffcccc],[0xffff3300ffff3300,0xffff0f00ffff0f00,0xff00cc00ff00cc00,0xf000f000f000f000,0xf3f3f300f3f3f300,0xf3f03300f3f03300,0xff00fff0ff00fff0,0xffff00ccffff00cc,0xcccccc00cccccc00,0xff000f00ff000f00,0xcccc0000cccc,0xccccffccccccffcc,0xf000f000f000f0,0xfff0fff0fff0fff0,0xfcccfcccfcccfccc,0xccffcc00ccffcc],[0xfc00cc00fc00cc,0xff000c00ff000c,0xffff0000ffff00,0xf0cffcc0f0cffcc,0xff00ff00ff00ff0,0x3300ffcc3300ffcc,0x3300f3f03300f3f0,0x33cc33cc33cc33cc,0x33ff00cc33ff00cc,0x33ff330033ff3300,0xccffcc00ccffcc00,0xfcfcfc00fcfcfc00,0xffcc00ccffcc00cc,0xffcc0f0cffcc0f0c,0xf3c0f3c0f3c0f3c0,0xfc00cc00fc00cc00],[0x330000003300,0xfcfc0000fcfc,0xcccc00cccccc00cc,0xfff00000fff0,0xfc00fc00fc00fc,0xc0ccccc0c0ccccc,0xccc0ccc0ccc0ccc,0xf00ff000f00ff00,0xccff0000ccff0000,0x3300ff003300ff00,0x3f003f003f003f00,0xcc00cccccc00cccc,0xcc00ff00cc00ff00,0xccccfcfcccccfcfc,0xccfcccfcccfcccfc,0xf000ff00f000ff00],[0xf0c0f0c0f0c0f0c0,0xf0ff0000f0ff0000,0xf3f30000f3f30000,0xff003300ff003300,0xff00ffccff00ffcc,0xff0cff0cff0cff0c,0xff0fff00ff0fff00,0xff33ff00ff33ff00,0xffc0ffc0ffc0ffc0,0xffcc0000ffcc0000,0xffccccccffcccccc,0xffccff00ffccff00,0xfff0ff00fff0ff00,0xffffcc00ffffcc00,0xf0f00000f0f0000,0x3030303030303030],[0x3333000033330000,0xc0c0c0c0c0c0c0c0,0xcccc0000cccc0000,0xfffff0f0fffff0f0]]
def s30_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,123,126,12,13],[14,15,124,16,17,127,128,18,125,135,19,129,20,143,140,141],[139,142,144,21,165,166,22,23,24,25,26,130,134,147,27,28],[29,30,138,31,32,153,148,33,164,161,137,133,136,168,169,146],[152,150,34,35,162,182,181,173,36,131,37,149,38,154,151,175],[176,157,159,39,40,167,172,41,178,42,171,43,44,45,155,156],[160,46,163,145,170,47,132,220,48,49,50,51,52,53,54,55],[177,56,57,179,58,59,60,158,61,62,63,174,64,65,180,66],[185,186,187,226,227,198,199,200,67,68,69,70,71,72,73,74],[75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90],[91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106],[107,108,109,110,111,205,202,206,201,215,112,223,207,193,216,221],[194,217,222,192,113,208,183,114,115,218,209,116,117,210,219,118],[213,119,120,196,224,197,225,214,195,121,212,184,211,189,188,204],[203,122,191,190]]
def s30_d_3 : List (List Nat) := decS s30_W 1 [127206036]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_3 : 1 = s30_d_3.length := by decide +kernel
def s30_d_4 : List (List Nat) := decS s30_W 7 [0x150192952b930595,0xa15019527930295,0x561795051ba5405,400547]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 5 [454144433]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_4 : 7 = s30_d_4.length := by decide +kernel
def s30_d_5_0 : List (List Nat) := decS s30_W 32 [0x1308496134029496,0x195961340894966,0x9059621308596213,0x6b62199305962133,0xb621c9307b621340,0x2130192961a13408,0x354029621405a296,0x93029621d9402961,0x54019613409b5219,0x5019520915019671,0x901950a213019661,0x40ab671540e9621c,0xf96214089f96213,0xcb862140bb57154,0x3408621a94086213,0x21308661350862da,0x21340db6ea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 7) (nx := s30_x_4) (decHints s30_P 82 [0x21cc1bc11be4f211,0x1ec17b11dc17bdb1,0xb2bab1d2f11d2f14,0x2f1e1bbfc1fc1fc2,0x2b7b2bf4f1e2f11e,0xe105f441fc411fc1,0xf2f125f1121915f1,0x93100c13d20e1f2f,3]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := decS s30_W 28 [0x1a94089613540896,0x62130fb62130eb52,0x1a943906213400c6,0xd939062136a39062,0xc40621a94fa06621,0x54067a1354062131,0x5405217954060a13,0xad94068a154051a1,0xa340621ca3406219,0xc340672b9340621b,0x34062090b3406212,0x930624c1340623c1,0x30620915c3066217,0x5621b930621c96c,2136979]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 7) (nx := s30_x_4) (decHints s30_P 76 [0x3d293003f3303f03,0x11bb002b449314d1,0x3f110e0113f1113f,0x2931ec0e0123f112,0x1493042ab12930c,0x633f00441bcdb1bb,0x1b40033f7]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := (s30_d_5_0 ++ s30_d_5_1)
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append s30_l_5_0 s30_l_5_1)
def s30_x_5 := toC16 s30_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_5 : 60 = s30_d_5.length := by decide +kernel
def s30_d_6_0 : List (List Nat) := decS s30_W 32 [0x213081b6213407c6,0x1340497213408497,0x4049661340496209,0x2a697213408c6713,0x9713403a69621340,0x32b4069721349c06,0x696209134069721,0x9620913405977134,0xa621340ac6213405,0x214a3402a7213082,0x1340bc62140e93b6,0x3903a72134083a72,0x297213402962134,0x1972154019662134,0x6209130196721340,0xc52130cc56213019,0xe9721540e962130d,7476032]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 60) (nx := s30_x_5) (decHints s30_P 581 [0x140e01e43340e943,0xf255660b0b5d4641,0x2200311f422a2201,0x21f411f3311f0311,0xb15743f631f33b45,0x53f44541fa2438b7,0x220020520525515,0x5507b0e055735f0,0x6655610e51b50e,0x5db0e5145f1105,0x20023350e953515,0x55755f1e065a6022,0xd1665f36d0d151e0,0x6611651e16610e67,0x8b2469d8d624375f,0xba850e610e651f3,0x844ab138b561e566,0x6100524428850e95,0x3f73f73f63f44622,0x8a544abbb2b0c556,0x161e020028850e95,0x151e055785f1e065,0x2200362ad4261f62,0x136d51f95f33603,0x60e01100710e7bd,0x2899a988717660,0x77a0015510e02202,0x43b371f0ba1e0a5f,0x81f2edddcd3181f2,0xa414a2899a988aa1,0xa91fa62214410012,0xeba44a00ffd91f0e,0xf491fa6241c3551b,0x50a1f012e0441d10,0xc10177b5f170020f,0x15c1e04c1003c002,0xcc1f3b1f2521514b,0x83f26200e2015c26,0x3c00c5f330b0322,0xe2d1f200e22b6c22,0x3f313393f0312110,0xf6c00110e04c109,0x3d5f3302e304fe20,0x2e3de21e15e015e,0x1e012e015e3e5f33,0x30f501012e01616,0xa0e01177f5f11e70,0x6fa11514b17c001,24961527]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := decS s30_W 32 [0x621405a521340ec6,0x721340f97621405a,0x772140f962140f95,0x21354087213fc408,0x21340877a2134087,0x6213086209130867,0x13408962134000d6,0x4010d67213408972,0x3906721343907213,0xd056213390620913,0x7213430d0621320,0x21340d40672134fa,0x1350d4062132b406,0x13aa4072136a4062,0xd40624b1aa406209,0x2091370d40721360,0x6135406209135407]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 60) (nx := s30_x_5) (decHints s30_P 692 [0x100624428860e968,0x16f60e1006656066,0x706fe010e6161166,0x515e0dc7552e7dc7,0x4747557dc144e015,0x40b4040e040dc474,0xc78ca11514b001d4,0x8c7706fe050152d8,0xc15515e08c7552e7,0x575755aa1512d5a8,0x10e5a40f0508c5a5,0x4243b3445126f0e5,0x319c1014f1f47a3f,0x314402f5d50f243b,0xf243b3dd14b2443b,0x660ba81e20044060,0x4220044ab42236fa,0x22f22f12f11e410e,0x7b50f4422f12f12f,0x28830e968224a1e4,0x336031654221e01e,0xe489981621221,0xf80f70f245224121,0xf54a480f70f70f80,0x42f5480f70f2db32,0xe01e28830e96840f,0xe346f63031656221,0x56f14b1601002210,0x322052f2a71fcd3,0x24220b3f0e3b3f63,0x322bbaa6220061fa,0x22062f362f3362f0,0x2aa090f00c3f2124,0x215e366f3302e35e,0x986896981e15e09e,0x62442116676f60e1,0x6161144265244100,0x9898072f25486f31,0x404004017796f00,0x989820024a460220,0xb0e48d9d9d8d8d9d,0x5424226400154460,0x1770b00949898482,0x2002022004040040,0x9498984814414541,0x4ed4141440e14d11,0x212a42400141414a,0x71e60024a38b1142,0x6bd060e06170010,0x1766009868969801,0x4a160016566e0202,0xf4413c248b340042,0x77d3f00171ac0182,0xf04c1e020212d3f,0xbac1e01010e05105,14]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_2 : List (List Nat) := decS s30_W 32 [0x621d94057135406,0x40621a9405621d94,0x406180d3405721a9,0x406190d340521793,0x406215b340621b93,0x772199340721c93,0x714a340620914a34,0x1a0d3406210b3406,0x19a3407219a34062,0x134062b0d1340662,0x34062c0d134062da,0x62e0d134062d0d1,0x901d134072f0d134,0x13406211d1340620,0x406231d13406221d,0x4061a213406ea213,0x7a2134068a213]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_2 : LevelN true s30_T 6 s30_d_6_2 := levelStep_fast (nl := 60) (nx := s30_x_5) (decHints s30_P 899 [0x5c0e1e3f11e3f1e1,0x17c10b1665532fac,0x1711704401102d00,0x40115517117ec171,0x52e1404040404101,0x147551ec0e155100,0x4050490f14ec4144,0x10f4492f1e010e,0x52f5e1552e13d9e1,0x511553e155160faa,0xd5155151551a0e15,0x515142f5572f113,0x612e77e00e510e51,0x16ce013e0677a6f7,0xf336983896980361,0x2d1f2262e2622b6,0x31e21656220a1f3e,0x20e3c6f3312e302e,0x98001e15e04e213e,0x1602d6f766986896,0x200b0f00a0f60e02,0x4406c0f16561e020,0x2e0177f3f98980e0,0x2202020404040404,0x898480e044045410,0x4002c2e0177bc949,0x6020214040404040,0x24a2f34b102204a4,0x8b05004f51ac0f01,0x6a116a11e6110d63,0x86896980e167da0e,0x106641f424211669,0x656160e01e60e160,0x6f33698389698036,0xb651456223e03e2e,0x14f66986896980b0,0x64401060e424224f,0x4224f14f31c65122,0xa983a0344a0b92f4,0xe2a2e20f6f398389,0xa0e154655223e0a3,0x231fa1198189a981,0x10061e50100e1424,0x7f398389a983a03,0x7a001551223e03e2,0x202001798789a98,0x1e1650e16e011e01,0x42441198981117fa,0x521144110100e142,0x398983327fa30326,0x1550e1223e04e201,0x4119898137f11445,0x124260401410e461,0x3e21398983a03422,0xfa0e14650e1221e0,0x42119a9898181147,0x1e1a0500e1a0e142,0x83852e357f030650,0x3e03e2ad22095989,0x54e3cc0322a646a5,0xf505e295989838cc,0x65615512e052e020,0x57557577d0f0022a,0x21e095989858d0f,0x562e052e030f5002,0xf5d5d02f00165616,0x4244959898585502,0x4125266050159c42,4]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_3 : List (List Nat) := decS s30_W 9 [0xa21340641d213406,0x58a134051a134050,0x305215b3052136a0,0x30620919930621c9,401817]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_3 : LevelN true s30_T 6 s30_d_6_3 := levelStep_fast (nl := 60) (nx := s30_x_5) (decHints s30_P 274 [0x9598983853367f03,0x450e62e0150e03e2,0x8984855aa77fa221,0x1415ac0e4a6c4949,0x2e31e2454a04040,0xf2e09e2cc5e3cc33,0x67e0b2f550b1e020,0xd0f75577677d0f7,0x440e16561e030fee,0xed4147e14d5e14d1,0x170017be141414a4,0x7117617f3f161447,0x46010101060400e1,0x1700171616414100,0x17117bc17bc14417,0x101012c0401e171,0xe100414e0f434f01,0x402287f770b1e01,0x42200140e0a0f60e,0x224417797f1e00c,0x140e0100b0f0040e,36688896]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := (((s30_d_6_0 ++ s30_d_6_1) ++ s30_d_6_2) ++ s30_d_6_3)
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append (LevelN_append (LevelN_append s30_l_6_0 s30_l_6_1) s30_l_6_2) s30_l_6_3)
def s30_x_6 := toC16 s30_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_6 : 105 = s30_d_6.length := by decide +kernel
def s30_d_7 : List (List Nat) := decS s30_W 24 [0x21340496213401b6,0x213402a621340696,0x213403a6213403b6,0x21340e9621340196,0x34061d62134051d6,0x34071d6213408621,0x43906213481d0621,0xa406213491d06213,0x934062135406213a,0x13406214a3406219,0x1340624b13406209,0x13406a1d21340662,114]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 105) (nx := s30_x_6) (decHints s30_P 1536 [0x3e2882292992282,0xb7f0e2a7f0e200e2,0x44f3302e31e29b22,0xe27b5e202244f5e3,0x599118515515e013,0x1201553f12088179,0xe0d7f115c7f1150e,0x743f171700170771,0xdb02b2e011551711,0x1e0110100e10ab50,0x9f0f5b86115bb511,0xd1f00f26885b1969,0x110600b162b2f1b6,0xb15b15b1cbeb5116,0x5b1f0f5b6f0f0e15,0x10b0b1f0f1555b16,0x1610b6155160d1d6,0x2821e0f1eb516155,0xb2200e203e282929,0xe31e210e2e7f0e2f,0xe20226d5e36d3302,0x7a0da3c5e01e25c6,0x3f12087991191881,0x705e10e00e120118,0x117f7f1717001707,0x100b0a2e0117117,0x83e101014c1e00e1,0x34f1121819911918,0x100e104f21e108f,0x7cae181fce1cb1e1,0x2821e0f01fe12caa,0xe202e2882292992,0xf38f1e228f0e218f,0x2e31e258f11e248,0x203e2c1f5e3c1f33,0x2e00e260f2e201f2,0x9008010bbd11e02d,0x2e022e0208800909,0x8f11e078f68f1e01,0x1f762e098f072e08,0xc00fe0e1f2e7677e,0x801621f61e0ad04,0x22e020880090990,0xe0100b8f0e0a8f3e,0xe01ce015e7c8f777,0x20e0839090832e17,0x10e010e010e0100e,0x8f73003003233200,0x220022173773773d,0x831e16e020202020,0x9c4886b394993b6b,0xf140e210b1e014fb,0x323321ed1b4e8f72,0x66b33b6b33b7306b,0x2202023b6b36b6b3,0x647b2ac425c229c4,0xc6dd60db090f00b0,0x149b14839491832,0x41f114f8f114111e,0x9f131730132331e2,0x4202021131131130,0x110101122142242,0xe2928292821e1011,0xe215e319f3302e31,0xe292f0e229f0e202,0x12e09e202210e210,0x82829292821e11e0,0x5e3cd3302e31e292,0xe26b2200e203e2cd,0xe2b1f3e210e239f0,0xc6f1f65e00e2c0f3,0x2e31e2928292827,0xe203e215e349f33,0x122a1f0e259f0e20,0x7701e15e01e217e2,0x1179681879191860,0x61779f161710069f,0x99f189f120117117,0x60b0f2e01650f120,0xe160e160e01e1010,0x1010110011a0f000,0x8791818707701616,0x7a3f171700179191,0xf1a9f12011711711,0x2d00101131f120b9,0x1064f1090f054f00,0x110e032f0e1c9f5e,0x4f11000e100ad010,0x8300300323320e17,0x3a2f739090839080,0x22022a2f7377377,0x294f0200284f022e,0x6c0e0d9f6e00e200,0xba4f1000c0e010e0,0x9681819191868e10,0x9f1267e1611e9f16,0x61e163cb4f61621f,0x161e161160611011,0x3320e161c4f1e15b,0xfb38ba38b730fb32,0xb3fbfb39a839483a,0xf22001f284f028bf,0x42429c6b49c422b1,0x140010af0a0b0f,0x1dab4f0e202b054f,0x14fd10fc2f411afa,0x80800e7d4f777e0,0x6e0d4f2e79090809,0x19e0a0f5e020e02,0x32007d0e01010ba1,0x31c9b31c7309b323,0x9b831c1359b39b9b,0x94f0291c99b83948,0x22ac424c0f2060f2,0x64f10100e1414221,0x4003af2af110ab50,0x4af155142f61f001,0x82f40f1b4c2f45af,0x552e76af777e00e2,0xe090908090808017,0x5514e015e020e02a,0xcb1cb101012e0101,0xacb14ba14b0e1cb1,0x5958cb814b155cb1,0xf1f1bda4f194b9a8,0xc2f5251f1551ddaa,0xf121f1a120f30f25,0x58af7af0e1bb5574,0x4f171f52f0c3f150,0xeb5b52e1eb51c]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_7 : 24 = s30_d_7.length := by decide +kernel
def s30_d_8 : List (List Nat) := decS s30_W 1 [2176005]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 24) (nx := s30_x_7) (decHints s30_P 33 [0xc3ceb95e898896e8,0xfd00f2b6c10fb2f0,0x5c0dab2c7d1d1b7c,0xbdb40f4ce0f7b82f,11]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 252182251838631532
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (2863311530,8,[3,1,2,4],false) := mkSlice (w := 1) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) s31_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (858993459,6,[0,4,2,3],false) := mkSlice (w := 0) s31_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (65535,6,[3,1,0,2],false) := mkSlice (w := 0) s31_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (168430090,5,[1,3,4],false) := mkSlice (w := 1) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (4294901760,5,[3,1,2,0],true) := mkSlice (w := 16) s31_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (84215045,4,[1,4,3],false) := mkSlice (w := 0) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (11141290,4,[4,1,2],false) := mkSlice (w := 1) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (2863267840,4,[1,2,3],true) := mkSlice (w := 17) s31_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (15728880,4,[4,0,1],false) := mkSlice (w := 4) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SliceProp true s31_R s31_T (251662080,4,[0,1,4],false) := mkSlice (w := 8) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_12 : SliceProp true s31_R s31_T (255,4,[1,0,2],false) := mkSlice (w := 0) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_13 : SliceProp true s31_R s31_T (3435973836,4,[4,0,2,3],true) := mkSlice (w := 2) s31_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_14 : SliceProp true s31_R s31_T (240,3,[0,1],false) := mkSlice (w := 4) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_15 : SliceProp true s31_R s31_T (808464432,3,[0,4,3],false) := mkSlice (w := 4) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_16 : SliceProp true s31_R s31_T (3233857728,3,[4,0,3],true) := mkSlice (w := 6) s31_B s8_B s8_L (by decide +kernel)
def s31_Z : List SliceD := [(2863311530,8,[3,1,2,4],false),(4042322160,7,[0,1,3,4],false),(858993459,6,[0,4,2,3],false),(65535,6,[3,1,0,2],false),(168430090,5,[1,3,4],false),(4294901760,5,[3,1,2,0],true),(84215045,4,[1,4,3],false),(11141290,4,[4,1,2],false),(1426085120,4,[1,2,4],false),(2863267840,4,[1,2,3],true),(15728880,4,[4,0,1],false),(251662080,4,[0,1,4],false),(255,4,[1,0,2],false),(3435973836,4,[4,0,2,3],true),(240,3,[0,1],false),(808464432,3,[0,4,3],false),(3233857728,3,[4,0,3],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_16
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(5,[]),(7,[]),(3,[]),(8,[]),(12,[]),(10,[]),(1,[]),(11,[]),(6,[]),(14,[]),(0,[]),(9,[]),(13,[]),(2,[(3,1,3)]),(4,[(1,0,2)]),(2,[(0,1,3)]),(0,[(1,0,1)]),(2,[(2,2,3)]),(0,[(3,1,3)]),(0,[(1,1,3)]),(15,[]),(2,[(0,2,3)]),(0,[(2,0,3),(1,1,4)]),(1,[(1,1,3)]),(16,[]),(0,[(2,0,3)]),(0,[(2,0,1)]),(4,[(2,0,2)]),(0,[(0,0,3)]),(5,[(3,0,3)]),(1,[(1,1,2)]),(0,[(0,0,3),(1,1,3)]),(0,[(3,0,1)]),(0,[(2,1,3)]),(0,[(3,0,3)]),(0,[(0,1,3)]),(0,[(1,0,3)]),(1,[(2,1,2)]),(0,[(0,0,1)]),(2,[(2,1,3)]),(1,[(1,1,3),(3,2,4)]),(4,[(3,0,2)]),(0,[(0,0,3),(1,1,4)]),(1,[(2,1,2),(1,3,4)]),(1,[(2,1,3)]),(2,[(0,1,3),(2,0,4)]),(0,[(2,0,3),(3,1,3)]),(0,[(2,0,1),(1,1,3)]),(0,[(1,0,1),(3,1,3)]),(0,[(3,0,3),(1,1,4)]),(7,[(1,0,1)]),(0,[(1,0,1),(1,1,3)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,5,6,9,10,11,13,14,15,16,17,18,19,20,21,22,24,25],[0,1,4,7,8,12,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,8,32,64,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432]
def s31_QM : List Nat := [1,2,16,128,256,4096,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 54 54 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffccccffffcccc,0xff000000ff00,0xff000000ff000000,0xffccffccffccffcc,0x3030303030303030,0x3300330033003300,0x3333000033330000,0xff30ff30ff30ff30,0xcccc0000cccc,0xfcccfcccfcccfccc,0xff00cc00ff00cc],[0xf0f000f0f0f000f0,0xccccffccccccffcc,0xcc00cc00cc00cc,0xffcc0000ffcc,0xcccc00cccccc00cc,0xf0f0fff0f0f0fff0,0xffff00ccffff00cc,0xff00cc00ff00cc00,0xf000f000f000f0,0xf000f000f000f000,0xc0c0c0c0c0c0c0c0,0xffffff00ffffff00,0xccffccccccffcccc,0xaa22aa00aa22aa,0xfff0ccc0fff0ccc,0xffff3030ffff3030],[0xcc00ff00cc00ff00,0xf0f0c0c0f0f0c0c0,0xffffc0c0ffffc0c0,0xff000000ff0000,0xcc00cc00cc00cc00,0xfccc0000fccc,0xccffcc00ccffcc,0xffcccc00ffcccc,0xffff0000ffff00,0x3030ff303030ff30,0x3300333033003330,0x3333003033330030,0x33cc33cc33cc33cc,0xc0c0ffc0c0c0ffc0,0xf000fcccf000fccc,0xff303030ff303030],[0xffc0c0c0ffc0c0c0,0xffcc00ccffcc00cc,0x330000003300,0xaaaaaa00aaaaaa,0xf00ff000f00ff00,0x22aa22aa22aa22aa,0x30f030f030f030f0,0x3300ff003300ff00,0x3333330033333300,0x3f003f003f003f00,0x8888aaaa8888aaaa,0xccccfcfcccccfcfc,0xccfcccfcccfcccfc,0xcf00cf00cf00cf00,0xfcfcccccfcfccccc,0xff000f00ff000f00],[0xff003300ff003300,0xff00ffccff00ffcc,0xff00fff0ff00fff0,0xff330000ff330000,0xff33ff00ff33ff00,0xffc0ffc0ffc0ffc0,0xffcc0000ffcc0000,0xffccccccffcccccc,0xffccff00ffccff00,0xfff0ff00fff0ff00,0xffff00f0ffff00f0,0xffff3300ffff3300,0xffffcc00ffffcc00,0xfffff000fffff000,0xffffffccffffffcc,0xf0f00000f0f0],[0xcccc0000cccc0000,0xf0f00000f0f00000]]
def s31_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,54,19,20,21,22,23,24,25,26,84,27,28,29],[56,58,86,67,30,31,66,57,32,33,59,85,34,64,69,35],[36,37,62,79,81,80,92,63,71,73,93,55,65,60,88,61],[38,82,39,70,78,75,87,90,77,68,83,72,74,40,130,76],[41,42,43,89,91,44,45,46,100,105,106,107,121,47,48,49],[50,51,52,53,112,109,95,113,108,96,101,123,131,115,97,124],[98,114,99,125,126,116,94,117,127,128,120,103,129,104,122,119],[118,102,111,110]]
def s31_d_5 : List (List Nat) := decS s31_W 1 [0x53973106]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_5 : 1 = s31_d_5.length := by decide +kernel
def s31_d_6_0 : List (List Nat) := decS s31_W 32 [0x9310ca7425930496,0x1066523100967425,0x9a9658231067233a,0x14a642314a523102,0x969642310da65423,0xa652731069743101,0x5a62310fa552310e,0x975423105a742310,0x6423100b65273100,0x423101b643931019,0x23102b66a2310296,0x42314b0642303b54,0x2791b90648317a06,0x98910642c91b9064,0xb10642c989106427,0x10752738a1074235,0xd927310658273]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_0 : LevelN true s31_T 6 s31_d_6_0 := levelStep_fast (nl := 1) (nx := s31_x_5) (decHints s31_P 462 [0x2e64c4c63b1e61e0,0xe6cbcb6cb63b3b60,0x20e516b1e5991e55,0x2f00fe5220e62116,0x1e55ea1e61e50ea2,0xa0e6ac663aaca6ac,0xaac65353667aac,0x251211207701221a,0x165335364b331152,0x61e10e2122993e51,0x71e61e326262b2b2,0xa5e31e7be3221e,0x110322302201661a,0x8b6cb0612e60e5b0,0x90e2711771a00a16,0xbcb7979022030031,0x110b757005590e7c,0xb0e051033055a00a,0x23b2b0e53b322313,0x22a00a261123b002,0xe322100135530770,0x1e7de31e61e11e71,0xe27012210a0a1e3,0x1133971221311309,0x30a0a6677333b0e3,0x7262e21e30770223,0xe722373e361e2337,0xe23377262e21e31,0x23377220a0a33226,0x373e33e21e307702,0xe21e31e722337722,0x11001010b4c0a0a1,0x254b0e6022031130,0x5616b13e52b2b0e5,0x51e2522951e9626]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_1 : List (List Nat) := decS s31_W 8 [0x439731069a273106,0x46b2310648e93106,0x7b23106543923107,0x425930648b231064,5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_1 : LevelN true s31_T 6 s31_d_6_1 := levelStep_fast (nl := 1) (nx := s31_x_5) (decHints s31_P 151 [0x220062112b2b0b2b,0xb8b73b0e575229,0x7733111e3220e570,0xb7171770a0a223b3,0xb5005020231310bc,0xa0a522626578b703,0x2123030313190e70,0xb3131330a0a51151,0xe155331212707066,0xb660066000b5b550,0x3b6330e6006063]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6 : List (List Nat) := (s31_d_6_0 ++ s31_d_6_1)
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := (LevelN_append s31_l_6_0 s31_l_6_1)
def s31_x_6 := toC16 s31_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_6 : 40 = s31_d_6.length := by decide +kernel
def s31_d_7_0 : List (List Nat) := decS s31_W 32 [0x310f9497423109b6,0x99674230a1049742,0x9672310aa6642310,0x6723102966423100,0x4231b906742311a0,0x2791066423891067,0x5231066482310674,0x42c910662a231066,0x2310a96482310a97,0x230199964231ab54,0x310f974273109974,0x1069742310696542,0x1cb542310bb65423,0x974231019097423,0x4273100974231029,0x4210db5542310097,0x2310197482310197,84]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_0 : LevelN true s31_T 7 s31_d_7_0 := levelStep_fast (nl := 40) (nx := s31_x_6) (decHints s31_P 1479 [0x2202eb22a20200e2,0xe30e232200228287,0x1e31e21e31e71e29,0x9b171770b1015e2,0x9b0e80b066a00a0,0xc0b9b730b0e59b30,0xb6619b0b10b2b2b4,0xb9b69b0b62260b0,0x166a00a0e60b0b66,0x80e0616160f6db10,0xb66db336595db308,0x18b6db10b4c2b4c2,0x220e60b0e6db6616,0x4b11e37d530e60b6,0x50e3973370f73313,0x650e2553575753e3,0x3350e35364b33536,0x3233232323232bc5,0x79e30e24e5cc556e,0x27280f970025e31e,0xe870173b1a00a007,0x7977533590e70070,0x5c0e797962293553,0x22b22b20e692e70b,0xb62b3e6266216261,0xb4b65653e60e2662,0xb62b0b2b0b2b32f2,0x2a00a5e61e0b2b62,0x4b0e1727241f9711,0x3590e70070e87017,0x90e2993553797735,0x3290e70b4b90e766,0x72e24b112eb4b232,0x23e3223290f7228d,0x2336262e21e31e72,0x4b3e23232232261e,0x32ad7229d72214b2,0x1e761e233223e322,0x1e23226262e21e3,0x290f0e2ad0e2a202,0x71e29e30e2322872,0x36e21e362e21e31e,0x33dc733133b11e32,0xe353e353bd50e397,0x5650e353755766c0,0xe212e212e20e50e2,0xe29e2b112e212ec5,0x264b6c65c0b0b4b1,0x3ee257e260b0b626,0xe31e71e29e31b0e2,0x31e232e21e362e21,0x228d0e29d0e230e2,0x25e372e30e232207,0x21e362e21e31e71e,0x779133b15335236e,0xe54b3e565631139,0x2561e595593b3b56,0x12a21b21b0e20e52,0x20282820210e2eb2,0x2b52b50e2321210e,0xb0b91e21e52b52b5,0x29559fc2e2655690,0xa3a3a32ea3a3a56e,0xa5a0e463553a77a3,0xe137e1a0f3115e43,0x31e702fe30e15e33,0xd25435bd3575757e,0xe35331d0e344520,0x377366b3353316b1,0xb2b2b5b335351e35,0xb40b0b6613b3b10,0x2022705b0440b0e2,0x60b5b0b0a0a70b70,0x5b00e60b0b1e69b,0xb53530b0b80b808,0x4515a51b51b5a59b,0x50e2058585051545,0x522ce54551211524,0x92e56226cd2e51e9,0x1e2b5250e2559229,0x24225b0b0b5b1441,0x252b2b326442d0e1,0xf260e251f3b3b2b2,0x61e22d0b22961f61,0x313001b01b0e05e2,0x41e080830e010e39,0x1e01e4be082e481e,0x7e41e030e01e41e3,0x9e13a3a3a32ea1e1,0x803053537a7a3a5a,0xe17533583805087,0xa690b93375dd593,0xb7110070e87017a0,0x3b1170e171790b70,0x84802083b8440771,0xb60e13b71f2b2b3b,0xa443b2ed23b463b0,0x83b013baa3b0e03b,0xb71f117997003b0e,0x51e0b113b0e13b10,0x81f794407977533,0x43375b0f59344707,0x9970a7a070a79422,0x87800b3d713b10e7,0x2b3b779792e78070,0x63bc0f60e13b5b2b,0x828440443b0e23b4,0xb10a0afb5b848020,0xfb3b13b1e13b0e13,0x5c3d83b80803b05b,0x15e01e11e0119797,0x72e393935e15e01e,0x1e3133163630e173,0xe175576164e17171,0x61642f2b2b656560,0x34460e264110b60b,0x353b144622322544,0x9796162e1613b135,0x11cd3b535363667]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_1 : List (List Nat) := decS s31_W 32 [0x42310eb648230196,0x2310fb6482310297,0x42311c5423100c64,0x823ba06427311a07,0x232c10642317a064,0x233c106423891064,0x234c1064233a1064,0x27910554230a1074,0x59310654238a1074,0x273107425c310642,0xa273106527310648,0x27c3106426c31062,0x2e9310742e931064,0xc2310648c2310654,0xc231054392310649,0xcc231064bc23106a,4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_1 : LevelN true s31_T 7 s31_d_7_1 := levelStep_fast (nl := 40) (nx := s31_x_6) (decHints s31_P 1482 [0x1e506fe31b3e15e3,0xb3a31e51e30e11e7,0x38383035e1a31b31,0x1e45e31e15e40e10,0x637b3657e41e3de1,0xf360e56397791655,0xeb3b6454252434d0,0xe12b3b2b52f13b11,0xb3b3b0b11616160,0xa54fc23b2440e611,0x6090e2a51b2b1b2b,0x2161645451609868,0x2b52b52b52b5161e,0xe5690b3b92b222e5,0xe6229955961e2661,0x1001b01b0e056220,0xe1008080e082e18,0xe19e01e143232343,0x2eaabaaba1e37e0b,0x6556a0b0ba1e45a5,0xa35355e46a5a1e4,0x91417977970a7a07,0x94355344717191f7,0x716b190e744927c2,0x779790e780800b6b,0xa0f51135e1de33e1,0x30e11e71e51e31e1,0x31b3a31b3a31e51e,0x31323eb3131e49e,0xe411e40033838833,0x1e40e3d0f331e712,0xe01b4e07e4371e3,0x20b3b990b03fe01b,0x930b408080403b1e,0x13b828210b33b595,0x333b334b9220b5e0,0x73eb1b3a3b1b3aeb,0xb774b0e23222b2e3,0xc61e26334b3b333,0x14b13b4303b87870,0x2263773161e21643,0x1b0e01b4e062237,0xb0b3b0b71e5703fe,0x7858517008080e03,0x57575e0472727471,0x51b3ba551f553b0e,0xe41e5950b51b62fa,0xe461e56990b3b994,0x525160980b83b093,0x49559441410e4165,0x1b0e01b4e04cc5e,0x9331e083138313be,0x10080830101e60e3,0x30e0432323430e01,0x5b2b5b2b692e35e0,0x6161fd63b10a0a0b,0x4224660b1e6db0e,0xb8ce0f602022606,0xdb653536680800e6,0x5e06226399302fe0,0x4141020a3e2b9223,0xc60e20b0e20c3b3b,0x5b0c820b411465b0,0x220b2f0f0b0202e2,0xee01b0e01bce0229,0x68bdbfd3b6339933,0x34e0dc0080e080e0,0x200f23b468319198,0x1b0e01bce0939346,0x1e960e43e01e41e0,0xfb0080e080e03e46,0x84365959361e40e0,0x337b0e31e4841414,0xc0e350e313b14e35,0x50e3755753377361,0x525254335353537d,0xb2bec2bec2b6b44,0xbec72f2bec63e42b,0x43d0b0b6b2b222b2,0xb64e466b1c641441,0x442440b22f0f60b0,0x3e45e352d252610f,0x51e31e41e73222e3,0x452251e31e465252,0x1b8e00e4bc54424,0x3e3139313be01b0e,0xe080408040622639,0xe131e2343828243a,0x4e31b3a31b3a2e31,0x8303830306fe1322,0xe2430e17227371e3,0xb31b3a7e31e23431,0x3224e31b320f3a31,0x30f33431343131e7,0x38303830362260e3,0x12430e272270e373,0xf62e2b31e234312,0x663b41413221e2b4,0xb60b60b0b6260e2,0x5264112144622722,0xb5a8e51e12267e26,0x504fe152251b5a51,0x1922985058502e59,0xe0451e24551e250e,0xe50b55e01b0e01be,0xe0622601f510e512,0x50e062e080408044,0xbce04582824551e2,0x15dd2e55e01b0e01,0xbcbc0f0b851585,0xb0f54e080108014e,0xb51e145252542e5,0x495599e13e41e595,0xe41b5a51b5aae55e,0x6515251562e51e91,0x485058502e5951e4,0xe14450e4111e459e,0xe11e01b0e01b8e02,0xe086e03e180e18a,0x5252542e50e11e08,4]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_2 : List (List Nat) := decS s31_W 14 [0xec2310648dc23107,0x48231074fc231064,0x423106400d231065,0x2310610d423106d9,0x310620d4231066a4,0x10630d4231069a42,0x550d42310640d423,14230288]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_2 : LevelN true s31_T 7 s31_d_7_2 := levelStep_fast (nl := 40) (nx := s31_x_6) (decHints s31_P 591 [0x313b10e561e53535,0x3139559797963b56,0x6b44562e52561e51,0xaa1f2e373a1f33b3,0xe70c1e41b3a3b1b3,0x736e4336b3b333b1,0x31e48703b8700c37,0x41414e416b2313b3,0x1b5a51b5a6e51e14,0x58502e504fe11e4,0x2b82fbe40e11e485,0x6161e13b35352b3b,0x790b3b3b0c6160e1,0x3530f3b36c1c1179,0x3b4223b2443b53b5,0xce01144522322544,0x2e51e01e41b0e01b,0xe086e01e46510e51,0x2b51e182e48be480,0x2a22b2e2521e52b5,0x955906fe11b0e21b,0x82028202b1f2e292,0x15240e24252e20d2,0xe01b0e01b03fe00e,0x10e2120b2e275571,0x80e082e028e011f2,0x4fe08242824253e2,0xb990b1e01b0e01b0,0xe082128212ed2e20,0x52e232e280108018,0xe32b32b32b32b0e0,0x70b1b0e21b2a2e22,0xe21262e236630b7,0x2028202e23773621,0xe242124212e2328,0xce11b0e01bce01e1,0x280e08ae01180e18,0x32b4e152e232e27c,0xb0e21b2a2e22e32b,0x8202e2377304fe11,0x40e24232e2328202,0x1b0e01b01fe00e1,0x6210e212e239931e,0x4282e23280e08ae0,0xb2a2e29e50e04282,0x62e21e51e91b0e21,0x5282028202e21e52,0x2b52b51e11e252e2,0x2995599e12b222e5,0x5220db1f2]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7 : List (List Nat) := ((s31_d_7_0 ++ s31_d_7_1) ++ s31_d_7_2)
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := (LevelN_append (LevelN_append s31_l_7_0 s31_l_7_1) s31_l_7_2)
def s31_x_7 := toC16 s31_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_7 : 78 = s31_d_7.length := by decide +kernel
def s31_d_8 : List (List Nat) := decS s31_W 18 [0x231060d642310496,0x4231099642310664,0x42310aa642310f96,0x4231019642310096,0x42311a0642310296,0x23170d064231ba06,0x380d1064230a1064,0x4823106427310642,0x2a4231065423106]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelN true s31_T 8 s31_d_8 := levelStep_fast (nl := 78) (nx := s31_x_7) (decHints s31_P 1048 [0x183e14d11b11b0e1,0x1a2f0e192f0e1018,0x4d2b4d2b4d1e1bb1,0x5c4be142242b4d2b,0x2244224c1f00fc1f,0x2f010e01b01b0e04,0xe0c2f0e084810e0b,0x1e01e81e00e8d2f0,0x2240b990b1e84004,0x32c242242e842e84,0x2e2fcd122c31b21b,0x78288e0f70217d8b,0xc50f8c20e4f2f02d,0x42242e3732c32c32,0x243cc10f3fc7740f,0xe4224377320f42bc,0x1b11b0e146c48c20,0x17b11018183e11d1,0x123f41e113f03f1e,0x11d51d2e5951d51e,0x70f995591e101f7e,0x1b0e05cc5ed70f9,0x810e033f010e01b,0x1e040e043f0401e8,0xb755702e85e01e8,0xe803e8080b00f11f,0x5d41b41b0e457571,0x8480e410e453f414,0x5d55d50e450f4404,0x1e455d555d5950b5,0x5591e4655690b0b9,0x1b01b0e046c6e49,0xf0e063f0e0811e80,0x100140e083f04073,0x1912e8185e01e808,0x2e801e8ad160f18d,0x31b31b33c39fc99d,0x78387037b7c1c3c,0x31468b393f6430e1,0x133c362e3733c13c,0x101f117c1c118d17,0x36370b763773610d,0xfab441b41b1b1e46,0xe4048480e4bb4491,0xbab1e1b3f0e4a3f0,0x6abab6ab0b0bab1a,0x16130f1ad10b11e4,0xf5e460b0b6411441,0x1e11b1011b0e1420,0x3f0e1811e85e01e8,0xe1d3f0e1c0f0e1c,0x40f9bd5e86e13e84,0xf121f11b11b0e19,0x62e37321f1e11b19,0xf01181884e1321f3,0x40e1e3f0e13c11f0,0xb7637735e1fd3e1,0x1b16d11b0e163637,0x6d6d66d0b0b6d1e1,0xf0e1018183e11e46,0x147e1411b0f0e1f3,0x1b4e05e460b0b61e,0xf016e01e8081b0e0,0x1f639931e8001004,0x14f0401e80865cd,0xe093933e801e840e,0x1e8081b4041b0e41,0x8441424f412e41e0,0xf0e48481e469961e,0x42e804e8d0f0e434,0x3739c39c39c1e488,0xb4dd49c41b41b0e4,0x77bd1e439c339c31,0xe1f3441444f4149d,0x840483e4f1f443ed,0x402f1e42c3e43773,0xb2e5957b5157b12e,0x7b57b51b57b51b57,0xc7c1c11fd1191dc1,0x55930f112f17c3c1,0x1dc9dc9890585099,0xf5454f510f5e1f0e,0xb1bb2b14580f3d31,0x42bbb2bbb2bbb2bb,0xb2bbb21b2bb2b422,0x10d112f160f1fb11,0xb11ffbd1f2e41141,0x8fb0282064f4224f,0x284f74f4bc22f1f4,0x50e1a0f41f8b231f,0x241e52b52b52b52b,0x1b550f21b250f542,0x164224655690b0b9,0x24955981f61231f2,0x2402f48902820942,0x8c2c22e48c]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
def s31_x_8 := toC16 s31_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_8 : 18 = s31_d_8.length := by decide +kernel
def s31_d_9 : List (List Nat) := decS s31_W 1 [4337925]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_9 : LevelN true s31_T 9 s31_d_9 := levelStep_fast (nl := 18) (nx := s31_x_8) (decHints s31_P 26 [0xc3d2d20f88cdde1b,0xbc7d8b80f10f40fc,0xdde0f800f88c86c8,64604]) s31_cfg s31_l_8 s31_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 10 := lowSearch s31_B s31_l_9 (by decide +kernel)

def s32_T : Nat := 2016768139881938928
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,26,27),(1,16,18),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (2290649224,5,[2,3,4],false) := mkSlice (w := 3) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (252641280,4,[0,1,3],false) := mkSlice (w := 16) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (4278255360,4,[4,2,1,0],true) := mkSlice (w := 8) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (67372036,3,[3,4],false) := mkSlice (w := 2) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (572653568,3,[2,3],false) := mkSlice (w := 17) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (84213760,3,[1,3],false) := mkSlice (w := 16) s32_B s0_B s0_L (by decide +kernel)
def s32_Z : List SliceD := [(4294901760,7,[0,1,2,3],false),(2290649224,5,[2,3,4],false),(252641280,4,[0,1,3],false),(4278255360,4,[4,2,1,0],true),(67372036,3,[3,4],false),(572653568,3,[2,3],false),(84213760,3,[1,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(2,[]),(3,[]),(5,[]),(6,[]),(0,[]),(1,[(3,0,1)]),(1,[(1,0,1)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(2,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,2,3),(3,2,3)]),(0,[(3,0,3),(3,2,3)]),(0,[(3,0,3),(1,2,3)]),(0,[(1,2,3),(3,0,4)]),(0,[(3,0,3)]),(1,[(0,0,1),(1,0,1)]),(1,[(0,0,1)]),(1,[(2,0,1)]),(1,[(1,1,2)]),(1,[(2,0,1),(2,2,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,18,19,20,21,22,23,24,25,27,28],[0,1,2,3,16,17,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728,268435456]
def s32_QM : List Nat := [1,2,4,8,65536,131072,67108864,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 23 23 1023 21 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1049601]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xfff0fff0fff0fff0,0xaa00aa00aa00aa00,0xf000f000f000f00,0xeecc0000eecc0000,0x5500550055005500,0xf000f000f000f000,0xcc00cc00cc00cc00,0xf500f500f500f500,0xcc00cc00cc00cc,0xf000f000f000f0,0xee000000ee000000],[0xffccff00ffccff00,0xff00ff00ff00ff0,0xfcf0fcf0fcf0fcf0,0xff0f0000ff0f0000,0x5f005f005f005f00,0xa0a0a0a0a0a0a0a,0x44cc44cc44cc44cc,0xa0a0a0a0a0a0a0a0,0xaaa0aaa0aaa0aaa0,0xf0fcf0f0f0fcf0f0,0xf1f0fff0f1f0fff0,0xf4fcf0f0f4fcf0f0,0xcc000000cc0000,0x1100ff001100ff00,0x44cc000044cc0000,0x55f055f055f055f0],[0x5f505f505f505f50,0xc000c000c000c00,0xc0ccc0ccc0ccc0cc,0x2a2a2a2a2a2a2a2a,0x3f003f003f003f00,0x4c4c4c4c4c4c4c4c,0x5550555055505550,0xeecceecceecceecc,0xaa0aaa0aaa0aaa0a,0xaa22aa22aa22aa22,0xcc0ccc0ccc0ccc0c,0xccc0ccc0ccc0ccc0,0xf0fcf0fcf0fcf0fc,0xff0aff0aff0aff0a,0xffa0ffa0ffa0ffa0,0xffc0ffc0ffc0ffc0],[0xaa00aa00aa00aa,0xc0c0c0c0c0c0c0c,0xc0c0c0c0c0c0c0c0]]
def s32_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,24,26,25],[23,33,13,27,14,15,16,29,17,18,32,19,34,28,30,20],[31,40,41,44,45,46,35,36,52,55,21,22,49,56,48,53],[60,59,57,39,61,43,38,47,37,62,58,50,51,42,54]]
def s32_d_3 : List (List Nat) := decS s32_W 4 [0x86400a8647936964,44576794]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 4 [17425]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_3 : 4 = s32_d_3.length := by decide +kernel
def s32_d_4 : List (List Nat) := decS s32_W 5 [0xa403864a503863a5,0x386503869650385,121]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 4) (nx := s32_x_3) (decHints s32_P 27 [0xb1411414b1012bfc,0xb45b401441100113,5]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_4 : 5 = s32_d_4.length := by decide +kernel
def s32_d_5 : List (List Nat) := decS s32_W 11 [0x1099247610248976,0x5151920951024895,0x9610326a5a903209,0x64150247a615024b,0x3924515039246038,21]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 5) (nx := s32_x_4) (decHints s32_P 66 [0xe0b311eb0e21310,0x10e0b3110d0b1311,0xb13310e0b0014c13,0x1e10e03e14b4e100,0x1e1eb2e12b5b8b3b,0x550e15eb1eb1eb]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_5 : 11 = s32_d_5.length := by decide +kernel
def s32_d_6_0 : List (List Nat) := decS s32_W 32 [0x326496103247497,0x3209596102475961,0x2478a715024c9610,0x3267610320976103,0x2947710329a47710,0x2476150324771032,0x324ba61032aa5150,0x1034d951036d9510,0x1031920961034ca5,0x15032da615032096,0x15024e9610324b96,0x5150326610322966,0xb51032fa5103ea6,0x2f9515032f961032,0x1b45150322947103,0x150322b47103]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_0 : LevelN true s32_T 6 s32_d_6_0 := levelStep_fast (nl := 11) (nx := s32_x_5) (decHints s32_P 655 [0x3001313030e01171,0x3040e03410010434,0xe2112232e24b5b21,0xe0332c4c31e2331,0xc8b533441e313413,0x2251313310e53114,0xe151080016bfb0e1,0xb055221551800180,0x1133400401704112,0x79b9b711779b449b,0x100110019b9b3131,0x115172e154451133,0x11714055313115,0x2110e271222b1402,0x221e7b1e37b7b61e,0x6e03e242e15e037b,0x1100400e19e21e02,0x2412660e20220100,0x1001e10e03e2111e,0x5e152e10e07e150e,0x1411e02e12e05445,0x11e012e012e0101e,0xe03e21e15e01e45e,0xc09e21e022e012,0x33150101550e10c1,0x3188133b31514171,0xb318ab0304ab8131,0xab3ab33abab37333,0x304bb81313388343,0x33bbbb370e318bb0,0x11007011343bb3bb,0x660e2000e2cb0100,0xe2cb2e271e122112,0x80e1223c2cb0e212,0x410012e05e208001,0x300101e4001e103,0x131512c3134e104,0x353351310e311503,0x2e10e03e10103435,0x1e55e12e05c57e05,0x17e20133011e21e1,0xe02e12e000fe2133,0x13311e046e042e13,0x51031331e134342e,0x3351310e31151331,0xe1013308e1353535,0x1332e1511332e152,0x22e130101135352e,0x213317e24133111e,0x3304100fe]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_1 : List (List Nat) := decS s32_W 8 [0x103b324615019246,0x1099324610393246,0x6a90324514b03246,0x16b0324615b0324]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_1 : LevelN true s32_T 6 s32_d_6_1 := levelStep_fast (nl := 11) (nx := s32_x_5) (decHints s32_P 223 [0xe23122333b313312,0x10100e13e24b3230,0x1e314140100e1414,0x121e14664200214,0x101510c1e100c02,0x16bfb101200c0215,0x41040102e156651e,0x12b141140300e141,0x2320e31466402204,0x2131503015103020,0x11e21e1366533020,0xfe213317e28b1331,0x22030301310e3102,0x2663e20201e20301,0x131220303013133,0x2663e20201e203]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6 : List (List Nat) := (s32_d_6_0 ++ s32_d_6_1)
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := (LevelN_append s32_l_6_0 s32_l_6_1)
def s32_x_6 := toC16 s32_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_6 : 40 = s32_d_6.length := by decide +kernel
def s32_d_7 : List (List Nat) := decS s32_W 14 [0x10324496103247b6,0x10324c9610324596,0x51032476103248b6,0x6610324e96103209,0x29b4610326510324,0x1924610322946103,0x1503246103]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 40) (nx := s32_x_6) (decHints s32_P 677 [0x211311235e01b010,0x16e0516361130e0,0x2e13311e05ae013e,0x230401d046e03435,0x6364430e021432d4,0x46e042e02b8e044,0x441415b3311e043e,0x23d12202001e2343,0x292e24d12202001e,0xe21e15d0e262661e,0x3317e23b13311211,0xe19e0207e24b9e21,0x516262117d0e16d0,0x5ae012e013e024e0,0x2251e21128b121e0,0xe140e1411e026e05,0x12e018e011626240,0x21e042e043e022e0,0x7071142241e2121,0x1c6b45c010142c11,0x21e1aa6262aa0e29,0x522a1cb7173c1211,0x122aa15b1fb2112a,0xaa1e24b221c6b22a,0xe0db2e01b9e0aa22,0xdbcb3b7c6c1e0db6,0x27e020db44dbdb44,0xad0e29d0e20e08d0,0x10e027e0226260e2,0x28c221e02ae022e0,0x2e121bd017e0108e,0x16e0516160e10e02,0x10e012e013e010e0,0x154455e11e058e0,0x51b10e01e1dd10cd,0x1b02b09c01011b51,0x1513c1ac11b0501b,0x8e0bc25e01b551b5,0xd0e21e022e022e01,0xe0226260e2cc0e2e,0xcee09e21e024e021,0x4fd421042e042e09,0xe0446460e40e0214,0xdc11e040e042e041,0xe21e12e4141fb1,0x6e26c2e11e20212,0xe2a8e21e11e20212,0x21e19e2ec1e26260,0x17c833ac128b118c,0x20f08130310f00f1,0x133dc21129522910,0x912299014303430f,0x21ca6b1c6b22ec22,0xe9322990e290e29,9658978]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_x_7 := toC16 s32_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_7 : 14 = s32_d_7.length := by decide +kernel
def s32_d_8 : List (List Nat) := decS s32_W 1 [1061445]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 14) (nx := s32_x_7) (decHints s32_P 30 [0x5b0fb5c03b03c1e0,0xb01c08b06b3e6cb0,0x5e62c4bccbc3e602]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 12304059309846744256
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) s33_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (2863311530,4,[1,3,4,2],false) := mkSlice (w := 1) s33_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s33_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (252645135,4,[3,0,1,4],false) := mkSlice (w := 0) s33_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s33_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (251662080,3,[0,1,4],false) := mkSlice (w := 8) s33_B s8_B s8_L (by decide +kernel)
def s33_Z : List SliceD := [(1431655765,4,[1,2,3,4],false),(2863311530,4,[1,3,4,2],false),(3435973836,4,[0,2,3,4],false),(252645135,4,[3,0,1,4],false),(4042322160,4,[0,1,3,4],false),(251662080,3,[0,1,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(5,[]),(4,[]),(3,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[6,7,10,22,25,27,29],[2,3,4,5,8,9,12,13,17,18,19,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [64,128,1024,4194304,33554432,134217728,536870912]
def s33_QM : List Nat := [4,8,16,32,256,512,4096,8192,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 6 6 131071 7 17 131072 (ofL [2251816993685505,4398080065792]) (ofL [1152921504606846975,576460752303423487]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s33_P : List (List Nat) := [[0,1,2,3,4,5]]
def s33_d_5 : List (List Nat) := decS s33_W 1 [4399365]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 10 [0x3354221010]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def stop_T : Nat := 5791404818264944298
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,19,23),(3,2,10),(4,7,23),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,10,[3,5,1,4,0],false) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,9,[2,3,0,5,4],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446462603027742720,9,[1,3,2,5,0],false) := mkSlice (w := 16) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17294086455919964160,8,[4,1,5,0],false) := mkSlice (w := 12) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (13889313184910721216,7,[3,5,4,0],false) := mkSlice (w := 6) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3689292520605548544,7,[2,3,0,5],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14757170082422194176,7,[3,5,2,0],false) := mkSlice (w := 18) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6124988953138320640,6,[2,4,1,5],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3674993371882992384,6,[2,0,4,5],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18446744069414584320,6,[0,3,1,4,2],true) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4026593280,5,[0,1,4],false) := mkSlice (w := 12) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (361700864190383365,5,[1,4,5,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (11574427654092267680,5,[4,1,5,3],true) := mkSlice (w := 5) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1229764173535182848,4,[2,3,5],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (360293467831665920,4,[1,4,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (11529390970613309440,4,[1,4,5],true) := mkSlice (w := 13) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (13511005043687472,4,[0,5,4],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (216176080698999552,4,[0,4,5],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (3472275313511104512,4,[3,0,5],false) := mkSlice (w := 20) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14355223815585792,4,[0,5,2],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (16492674420480,4,[0,1,5],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (67553994426286080,4,[5,1,0],false) := mkSlice (w := 20) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (6148914689804861440,4,[3,1,4,2],true) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12297829379609722880,4,[3,4,2,1],true) := mkSlice (w := 33) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (57421771435671756,4,[5,0,2,4],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (18374686483949813760,4,[0,5,1,2],true) := mkSlice (w := 24) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,1,4,2],true) := mkSlice (w := 40) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (72058693566333184,3,[4,5],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4415226381316,3,[3,5],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (72339069031481344,3,[3,5],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (5497558140160,3,[1,5],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (13510798885257216,3,[0,5],false) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (6124988951712235520,3,[1,4,2],true) := mkSlice (w := 40) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (3233857728,3,[3,0,4],false) := mkSlice (w := 6) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (13889313181676863488,3,[0,3,4],true) := mkSlice (w := 38) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (3435921408,3,[3,0,2],false) := mkSlice (w := 18) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (3689292519746568192,3,[0,3,2],true) := mkSlice (w := 48) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (4042260480,3,[3,0,1],false) := mkSlice (w := 20) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,10,[3,5,1,4,0],false),(3689348814741910323,9,[2,3,0,5,4],false),(18446462603027742720,9,[1,3,2,5,0],false),(17294086455919964160,8,[4,1,5,0],false),(13889313184910721216,7,[3,5,4,0],false),(3689292520605548544,7,[2,3,0,5],false),(14757170082422194176,7,[3,5,2,0],false),(6124988953138320640,6,[2,4,1,5],false),(3674993371882992384,6,[2,0,4,5],false),(18446744069414584320,6,[0,3,1,4,2],true),(4026593280,5,[0,1,4],false),(361700864190383365,5,[1,4,5,3],false),(11574427654092267680,5,[4,1,5,3],true),(1229764173535182848,4,[2,3,5],false),(360293467831665920,4,[1,4,5],false),(11529390970613309440,4,[1,4,5],true),(13511005043687472,4,[0,5,4],false),(216176080698999552,4,[0,4,5],false),(3472275313511104512,4,[3,0,5],false),(14355223815585792,4,[0,5,2],false),(16492674420480,4,[0,1,5],false),(67553994426286080,4,[5,1,0],false),(6148914689804861440,4,[3,1,4,2],true),(12297829379609722880,4,[3,4,2,1],true),(57421771435671756,4,[5,0,2,4],false),(18374686483949813760,4,[0,5,1,2],true),(18374966855136706560,4,[0,1,4,2],true),(72058693566333184,3,[4,5],false),(4415226381316,3,[3,5],false),(72339069031481344,3,[3,5],false),(5497558140160,3,[1,5],false),(13510798885257216,3,[0,5],false),(6124988951712235520,3,[1,4,2],true),(3233857728,3,[3,0,4],false),(13889313181676863488,3,[0,3,4],true),(3435921408,3,[3,0,2],false),(3689292519746568192,3,[0,3,2],true),(4042260480,3,[3,0,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(7,[]),(11,[]),(12,[]),(13,[]),(9,[]),(14,[]),(15,[]),(28,[]),(16,[]),(20,[]),(4,[]),(17,[]),(19,[]),(3,[]),(18,[]),(2,[]),(27,[]),(5,[]),(6,[]),(1,[]),(8,[]),(21,[]),(0,[]),(22,[]),(23,[]),(36,[]),(2,[(1,3,4)]),(30,[]),(25,[]),(3,[(1,2,3)]),(34,[]),(10,[(0,0,2)]),(37,[]),(33,[]),(2,[(2,3,4)]),(0,[(1,1,4)]),(6,[(1,1,3)]),(26,[]),(29,[]),(24,[]),(4,[(1,1,3)]),(35,[]),(1,[(1,2,3)]),(5,[(1,2,3)]),(2,[(3,3,4)]),(0,[(1,1,4),(0,3,4)]),(1,[(3,2,3)]),(3,[(1,0,2)]),(2,[(1,3,4),(0,2,5)]),(0,[(1,1,4),(0,3,5)]),(4,[(0,0,1)]),(4,[(2,1,3)]),(2,[(1,1,3)]),(0,[(0,3,4)]),(3,[(2,0,3)]),(10,[(3,0,2)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(0,[(3,1,4)]),(3,[(3,2,3)]),(31,[]),(0,[(2,3,4)]),(6,[(0,0,1)]),(0,[(3,1,3)]),(3,[(2,0,2)]),(2,[(1,3,4),(2,3,4)]),(3,[(1,2,3),(3,0,4)]),(1,[(1,2,3),(0,0,5)]),(0,[(0,3,4),(1,1,5)]),(5,[(3,2,3)]),(2,[(0,3,4)]),(2,[(2,1,4)]),(6,[(2,1,3)]),(2,[(0,1,4)]),(2,[(1,3,4),(3,2,5)]),(0,[(3,1,4),(2,0,5)]),(14,[(1,0,1)]),(32,[]),(3,[(2,0,1)]),(6,[(2,0,1)]),(4,[(2,0,1)]),(3,[(1,1,2)]),(3,[(0,0,3)]),(2,[(3,1,3)]),(6,[(1,1,3),(3,2,4)]),(2,[(0,1,3),(1,4,5)]),(3,[(1,0,3)]),(3,[(1,1,3)]),(1,[(2,2,3),(2,1,5)]),(0,[(0,3,4),(2,1,3),(1,4,6)]),(2,[(3,3,4),(2,1,5)]),(0,[(1,1,4),(3,3,5)]),(4,[(2,0,3)]),(1,[(2,2,3)]),(1,[(2,1,2)]),(0,[(2,1,4)]),(3,[(2,0,3),(1,1,4)]),(0,[(2,3,4),(1,1,5)]),(2,[(0,3,4),(1,3,4)]),(0,[(0,1,4)]),(1,[(0,1,3)]),(0,[(1,1,4),(0,3,4),(3,3,5)]),(0,[(1,1,4),(2,3,4)]),(2,[(1,3,4),(3,1,5)]),(1,[(2,1,3)]),(1,[(0,2,3),(1,2,3),(3,5,6)]),(0,[(2,1,3),(1,4,5)]),(1,[(0,2,3)]),(10,[(2,0,2)]),(10,[(3,1,2)]),(0,[(2,1,3),(0,3,4)]),(6,[(1,0,1)]),(2,[(0,1,3),(1,3,4)]),(2,[(3,2,3),(1,4,5)]),(0,[(3,1,3),(3,4,5)]),(2,[(1,1,4)]),(1,[(0,1,2)]),(2,[(0,3,4),(1,3,4),(3,5,6)]),(6,[(3,0,1)]),(6,[(2,1,2),(1,3,4)]),(5,[(1,1,3)]),(0,[(0,1,3)]),(2,[(1,2,3)]),(17,[(1,0,2)]),(0,[(3,3,4),(1,1,5)]),(3,[(2,0,3),(1,2,4)]),(0,[(3,1,4),(2,3,5)]),(5,[(3,1,3)]),(6,[(0,0,1),(1,3,4)]),(1,[(0,1,3),(1,2,5)]),(2,[(1,3,4),(0,1,5)]),(2,[(3,2,3)]),(4,[(0,0,1),(1,3,4)]),(6,[(3,1,3)]),(1,[(2,2,3),(3,2,3)]),(0,[(3,1,4),(2,3,4)]),(6,[(1,1,2)]),(0,[(1,1,4),(3,1,4)]),(6,[(2,0,3)]),(1,[(1,2,3),(3,2,3)]),(3,[(0,0,3),(1,2,3)]),(0,[(2,3,4),(2,2,5)]),(2,[(2,3,4),(3,3,4)]),(0,[(2,1,3),(2,4,5)]),(0,[(0,1,3),(2,0,5)]),(0,[(0,3,4),(2,0,5)]),(0,[(1,1,3),(3,4,5)]),(1,[(0,2,3),(1,2,3)]),(0,[(1,1,4),(0,3,4),(2,5,6)]),(3,[(3,0,3)]),(2,[(0,1,4),(1,3,5)]),(0,[(0,1,3),(1,4,5)]),(11,[(1,0,1)]),(10,[(1,0,2)]),(2,[(0,2,4),(3,2,3),(1,4,6)]),(4,[(0,0,1),(1,1,3)]),(2,[(2,1,4),(1,3,5)]),(0,[(3,1,4),(0,3,4)]),(1,[(0,0,3)]),(6,[(2,1,2)]),(6,[(0,0,1),(1,1,3)]),(2,[(1,1,3),(3,4,5)]),(0,[(3,1,3),(1,1,4)]),(2,[(3,2,4),(1,3,5)]),(2,[(3,1,4),(1,3,5)]),(1,[(0,1,3),(1,2,3)]),(0,[(1,1,3)]),(3,[(3,1,3)]),(2,[(3,1,4)]),(0,[(1,3,4)]),(2,[(3,2,4)]),(0,[(3,3,4)]),(2,[(1,2,4)]),(20,[(1,0,2)]),(2,[(0,2,4),(1,3,4),(3,2,6)]),(10,[(2,0,1)]),(2,[(1,1,3),(1,4,5)]),(5,[(1,2,3),(3,1,4)]),(2,[(0,2,3),(2,1,5)]),(0,[(2,1,3),(2,3,4)]),(2,[(3,2,3),(1,3,4)]),(1,[(1,2,3),(0,1,5)]),(0,[(2,1,4),(2,3,5)]),(0,[(0,1,4),(1,1,4)]),(2,[(0,2,4),(2,1,5)]),(0,[(0,1,4),(2,3,5)]),(2,[(3,2,3),(2,4,5)]),(3,[(1,2,3),(3,1,4)]),(0,[(1,1,3),(3,1,3)]),(0,[(3,1,3),(0,4,5)]),(0,[(3,1,3),(2,4,5)]),(1,[(0,1,2),(1,3,5)]),(10,[(0,0,2),(1,0,2)]),(0,[(3,1,3),(3,4,5),(2,2,6)]),(2,[(1,3,4),(3,2,5),(1,4,6)]),(1,[(0,0,4)]),(6,[(0,1,3)]),(2,[(3,3,4),(1,1,5)]),(0,[(0,1,3),(1,1,3)]),(0,[(2,3,4),(3,3,4)]),(0,[(2,1,3),(3,1,3)]),(2,[(3,2,3),(0,2,4)]),(6,[(1,1,3),(0,0,4)]),(0,[(2,1,4),(0,3,4)]),(0,[(0,3,4),(1,3,4)]),(2,[(2,2,4),(1,3,4)]),(10,[(3,0,2),(2,1,3)]),(2,[(1,2,3),(3,4,5)]),(0,[(0,1,4),(1,1,4),(3,5,6)]),(2,[(0,1,4),(2,3,5)]),(2,[(0,2,4),(1,3,4)]),(2,[(2,1,3),(1,4,5)]),(2,[(3,1,3),(1,4,5)]),(2,[(2,2,4),(1,3,5)]),(2,[(0,2,4),(1,3,5)]),(2,[(0,1,3),(1,3,4),(0,2,6)]),(3,[(1,2,3),(0,0,4)]),(2,[(0,1,3),(3,3,4)]),(0,[(1,1,4),(3,1,4),(2,0,6)]),(6,[(1,0,3)]),(2,[(2,2,3)]),(0,[(0,1,3),(2,4,5)]),(2,[(2,1,2)]),(6,[(2,0,2)]),(5,[(3,0,3)]),(2,[(2,2,4)]),(0,[(2,3,4),(1,2,5)]),(1,[(0,1,2),(2,3,5)]),(2,[(0,2,4)]),(6,[(0,0,3)]),(1,[(2,1,3),(1,2,5)]),(0,[(3,1,3),(1,4,5)]),(5,[(0,0,3)]),(2,[(0,2,3)]),(0,[(2,1,3)]),(5,[(1,1,2)]),(4,[(2,1,2),(1,3,4),(3,2,5)]),(4,[(1,1,3),(3,2,4)]),(4,[(2,1,2),(1,3,4)]),(21,[(3,1,2)]),(3,[(0,0,3),(1,2,3),(3,0,5)]),(0,[(1,1,4),(0,3,5),(2,0,6)]),(6,[(0,0,1),(1,3,4),(3,2,5)]),(2,[(3,2,3),(0,2,4),(1,3,4)]),(4,[(2,1,2)]),(3,[(2,0,1),(1,2,3),(3,0,5)]),(2,[(2,2,4),(1,3,4),(3,2,6)]),(0,[(3,1,3),(1,1,4),(3,3,6)]),(6,[(2,1,2),(1,3,4),(3,2,5)]),(2,[(0,2,3),(1,2,3),(3,5,6)]),(0,[(0,3,4),(3,3,4),(1,1,6)]),(0,[(1,1,3),(1,1,4),(0,3,4)]),(4,[(0,0,1),(2,0,3)]),(10,[(1,0,1)]),(0,[(2,3,4),(3,3,4),(1,1,6)]),(0,[(1,1,3),(1,1,4),(2,3,4)]),(4,[(1,1,2)]),(2,[(1,3,4),(3,2,3),(1,4,6)]),(1,[(0,0,4),(1,2,3)]),(1,[(3,2,4),(1,3,5)]),(0,[(1,1,3),(1,4,5)]),(2,[(2,1,3),(0,3,4)]),(2,[(2,2,3),(3,2,3)]),(2,[(3,1,3),(2,1,4)]),(0,[(0,3,4),(3,3,4)]),(2,[(0,1,2),(2,3,5)]),(0,[(1,1,4),(0,2,5)]),(4,[(1,1,3),(0,2,4)]),(0,[(1,1,3),(0,3,4)]),(3,[(2,0,3),(2,1,4)]),(5,[(1,1,3),(3,2,4)]),(3,[(1,0,2),(3,3,4)]),(0,[(0,3,4),(1,1,4),(3,5,6)]),(2,[(0,2,4),(2,3,5)]),(0,[(1,1,3),(2,3,4)]),(0,[(1,3,4),(2,3,4)]),(0,[(1,1,4),(3,1,3),(2,4,6)]),(2,[(2,2,4),(2,3,5)]),(2,[(0,1,3),(1,4,5),(0,2,6)]),(2,[(0,2,3),(1,2,3)]),(2,[(3,2,4),(2,3,5)]),(2,[(0,1,2),(1,3,5)]),(2,[(1,3,4),(0,1,5),(0,2,5)]),(1,[(3,0,3)]),(0,[(3,1,2),(3,4,5)]),(1,[(0,0,3),(1,2,3)]),(5,[(3,2,3),(1,1,4)]),(2,[(2,3,4),(1,1,5)]),(3,[(0,0,3),(1,2,4)]),(3,[(3,0,3),(1,2,4)]),(1,[(2,2,3),(1,1,5)]),(3,[(2,1,2)]),(0,[(2,1,4),(3,1,4)]),(2,[(2,1,4),(2,3,4)]),(2,[(2,1,4),(1,3,4)]),(0,[(0,3,4),(2,1,5)]),(2,[(2,1,4),(2,3,5)]),(2,[(0,1,2)]),(1,[(2,2,3),(2,4,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,9,10,11,13,14,15,17,19,21,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,44,45,48,49,50,51,52,54,60,62],[0,2,4,6,8,12,16,18,20,22,23,31,42,43,46,47,53,55,56,57,58,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,17592186044416,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,18014398509481984,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,4,16,64,256,4096,65536,262144,1048576,4194304,8388608,2147483648,4398046511104,8796093022208,70368744177664,140737488355328,9007199254740992,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 300 300 16777215 40 24 16777216 (ofL [281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xffffffff00000000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xf0f00000f0f00000,0xffffffffaaaaaaaa,0xff00ff0000000000,0xa0a00000a0a00000,0xff000000ff000000,0x5555555500000000,0x3333000033330000,0xaaaaaaaa,0xf0f0f0f0a0a0a0a0,0xf0fffff0a0aaaaa],[0x5555000055550000,0xf0fffff00000000,0xff00ff00,0x5500550055005500,0xf0f00000a0a00000,0x5050000050500000,0xff00ff0055005500,0x55555555aaaaaaaa,0xaaaaaaaa00000000,0xafafffffaaaaaaaa,0xaaaa0000aaaa0000,0xddddccccddddcccc,0xffaaffaaaaaaaaaa,0xffff000055550000,0xffff0000aaaa0000,0xf00ff000f00ff00],[0xfffffffff0f00000,0xffff0000,0xaa00aa00aa00aa00,0xffffffffa0a00000,0x5f00ff005f00ff00,0xffffffff50500000,0xf0f0000000000000,0xa0aaaaa0a0aaaaa,0x55005500,0xafafffff00000000,0xf0f00000,0x5500000055000000,0xffffffffff000000,0xffffffff55550000,0xff00ff00aa00aa00,0xa0a00000aaaaaaaa],[0x8888cccc8888cccc,0x55550000,0xeeeeeeeeeeeeeeee,0xffffffffcccccccc,0x5f5f00005f5f0000,0xffffff00000000,0x5f5fffff0a0aaaaa,0xf00ff00ff00ff00,0xf0f0f0f0c0c0c0c0,0xffff000000000000,0xffffccccddddcccc,0xf0000000f0000000,0xafaf0000afaf0000,0xaaaaffff00000000,0xffffcccccccccccc,0xf00ff005f00ff00],[0xafafffffa0a00000,0xf0f00005f5f0000,0xffaaaaaaffaaaaaa,0xdfdfccccdfdfcccc,0xf0a0f0a0a0a0a0a0,0xffffff00aaaaaa,0x3333333322222222,0xf0f0f0f0a0a0f0f0,0xffffffff55000000,0xffa0ff00ffa0ff00,0x5555555550500000,0x5f5fffff00000000,0x8c8ccccc8c8ccccc,0xffffffff0a0aaaaa,0xaaaa0000ffff0000,0xff00ff00cc00cc00],[0x2222222222222222,0xfafaaaaafafaaaaa,0xf0ffffff0f00000,0xff00ff00ffaaffaa,0xaaaaaa00aaaaaa,0x55ff55ff00000000,0xffffffffaa00aa00,0x5555000000000000,0xf0f0f0f0a0a00000,0xaaaaaaaaffffaaaa,0xff000000,0x3300330033003300,0x3333333300000000,0xffffffffaaaa0000,0x5555555555000000,0x55550000ffff0000],[0x5555ffff0000aaaa,0xf0f0f0f0a0f0a0f0,0xaa00aaaaaaaaaa,0xfffffffffafaaaaa,0xdcdcccccdcdccccc,0xaaffffff00000000,0xff00ff000000ff00,0xaa000000aa000000,0xaa00ff00aa00ff00,0xf0fffffaaaaaaaa,0xf0f0a0a0a0a0a0a0,0xaaffffffaaaaaaaa,0xf0a0a0a0f0a0a0a0,0xffffffff00aaaaaa,0xfffffff00000000,0xaaaaaaaaffaaffaa],[0xfffffffff0000000,0xf5f55555f0f00000,0xcccccccceeeeeeee,0x5555ffff00000000,0xccccccccddddcccc,0x5555555544444444,0xeeeeeeee,0xffffaaaaaaaaaaaa,0xf5f55555a0a00000,0xfffffff0aaaaaaa,0xfff0ff00f0f00000,0xf0f00000f5f05500,0xcccccccccccc,0xc0ccccccccccccc,0xf0f0000ffff0000,0xfcfccccccccccccc],[0xaaaaaaaaa0a00000,0xffffffffffaaaaaa,0xddccccccddcccccc,0xf0a00000a0a00000,0xff00000055000000,0xff55000055550000,0xffffffff55005500,0xff55ff0055550000,0xff00ff0055000000,0xaaaaaaaa0000aaaa,0xaaaaaaaaaaaa,0xff0000ffff0000,0xffffffff22222222,0xff00000000000000,0xffaa0000aaaa0000,0xf00ff000a00aa00],[0xa0aa00aaa0aa00aa,0xafaaffaaaaaaaaaa,0xf0000000f5005500,0xcfcfccccdfdfcccc,0x50500000,0xfff0ff00ff00ff00,0xf000f005f005f00,0xaaaaaaaa0a0aaaaa,0x3322332222222222,0xf5f5555500000000,0x5050505000000000,0x88cccccc88cccccc,0xa0a00000f0f00000,0xf0a0f000a0a00000,0xffaaff00aaaa0000,0xff555555ff000000],[0xffffffffaa000000,0xff00ff00aa000000,0xaa00aa00,0xaaaa0000,0x5500550000000000,0xaa00aa00ff00ff00,0xa0a00000f5a05500,0xff00cc00dd88cc88,0xdfdfccccddddcccc,0xf0fffff5a5aaaaa,0x5f5fffff5a5aaaaa,0x5f5fffff50500000,0xafffffffaaaaaaaa,0xffccccccddcccccc,0xafaf0000ffff0000,0xa0a00000],[0xcccc8888cccc,0xff00aa00ff00,0xffffffff000000,0x505555500000000,0xf00ff0000000000,0xf0affaa0a0aaaaa,0x5f5f000055550000,0xf5f00005f5f0000,0x5050000000000000,0x50500000f0f00000,0x55000000ff00ff00,0x55550000aaaa0000,0x5555555550000000,0xaaaa000055550000,0x5a5aaaaa5a5aaaaa,0x5f00ff0055005500],[0xf0000000ff00ff00,0xf0f00000fff0ff00,0xaaaaffff55550000,0xaf00ff00af00ff00,0xcc00cc00dd00dd00,0xcccccccc8888cccc,0xcf00cf00df00df00,0xdddddddd88888888,0xf0a0f0a0e0a0e0a0,0xf0a0f0f0a0a0f0f0,0xf0f0000050500000,0xfff0ff00ffa0ff00,0xf0f00000a0f00000,0xff00ff000f00ff00,0xff000000ffaaaaaa,0xff00ff00f0000000],[0xffff000055000000,0xffff000055ff0000,0xffffffff50000000,0xf0f000f0a0f000f0,0xaaaaaaaafafaaaaa,0xafaaffaaafaaffaa,0xaaaaaaaaffaaaaaa,0xff00ff005500ff00,0xff005500ff00,0x55000055550000,0xee00eeeeeeeeee,0x3030303020202020,0xee00ee00ee00ee00,0x55005500ff00ff00,0x5500ff005500ff00,0xaa00aa0000000000],[0xaaaaaaaa00aa00aa,0xaaaaaaaa88888888,0xaaffaaff00000000,0xdd00dd00dd00dd00,0xeeeeeeee00000000,0xffffffffeeeeeeee,0xff000000aa000000,0xff22ff2222222222,0xff00ff0022002200,0xffaaffaaeeaaeeaa,0xffccffcccccccccc,0xffff0000aa000000,0xffff0000aaff0000,0x55ff000055ff0000,0x505555550500000,0xf0fffffa0a00000],[0xeeeeccccddddcccc,0xdfccccccdfcccccc,0xa5a55555a0a00000,0xafa0ff00a0a00000,0xafaaffaa,0xffffcccccfcfcccc,0xf5f05500,0xf000000ff000000,0xf0f00005f0f0000,0xc0c0cccc8080cccc,0x1111111122222222,0x5050000055505500,0x50505050a0a0a0a0,0x5050f0f00000a0a0,0x50f00000f0f00000,0x50f000f0f0f000f0],[0x5550550050500000,0xf0f05050a0a00000,0xddddddddeeeeeeee,0x55555555f0f00000,0x55aaaaaa55aaaaaa,0x55ffffff55000000,0x5f0000005f000000,0x5f00ff00ff00ff00,0x8888ccccddddcccc,0xffa0ff00ffaaffaa,0xa0aa00aaaaaaaaaa,0xaaaa0000ffaa5500,0xaaaaaaaa5555aaaa,0xaaaaaaaaafaaffaa,0xaaffffffaa000000,0xaf00ff00ff00ff00],[0xafffffff00000000,0xf0a0a0a0a0a0a0a0,0xf0a0f0a0a0a0f0a0,0xf5555555f0000000,0xff00ff0050000000,0xff00ff005f00ff00,0xff00ff00a0000000,0xff00ff00f5005500,0xff50ff0050500000,0xffa0ff00a0a00000,0xffaaffaafaaaaaaa,0xffffffff0a00aa00,0xffffffff0aaaaaaa,0xffffffffa0000000,0xffffffffa0aa00aa,0xfffffffffa00aa00],[0xfffffffffaaaaaaa,0xf0f0a0a0a0f0a0a0,0xf0f0a0f0a0f0a0f0,0xf0f0f0f080a080a0,0xff00ff005f005f00,0xf0f0f0f0a0f00000,0xf0f0f0f0a0f000f0,0xf0f0f0f0a0f0f0f0,0xf0f0f0f0f0a0a0a0,0xfaf0aa00f0f00000,0xddddcccc8888cccc,0xa0aaaaa,0xf00ff00,0x55000000,0x5500ff00,0x55ff0000],[0xa0a0a0a0,0xaa00ff00,0x55550000ffffaaaa,0xbbaabbaa,0xdd00dd00,0xee00ee00,0xf0000000,0xffff00000f0f0000,0xfafaaaaa,0xaaaaaaaabbaabbaa,0xf0f0f0f0c0f0c0f0,0xffaaaaaa,0x550055005500,0xffffaaaaaaaa,0xaa00aa22aa22aa,0xf00000f0f00000],[0xff000055ff0000,0x500550005005500,0xa00aa000a00aa00,0xa0aaaaa00000000,0xa0aaaaaaaaaaaaa,0xaaaaaaa0aaaaaaa,0x3300330011001100,0x3333333322002200,0x4400440055005500,0x5000000050000000,0x50f0000050f00000,0x50f050f0f0f0f0f0,0x55000000ff000000,0x55000000ffff0000,0x5500550000005500,0x5500550044004400],[0x5500ff000000ff00,0x55550000ff550000,0x7777777722222222,0xffff5555aaaa0000,0x5555555511001100,0x55ff0000ffff0000,0x55ff55ff44cc44cc,0xa0000000a0000000,0xa0a0000000000000,0xa0f00000a0f00000,0xaa000000ff000000,0xaa000000ffff0000,0xaa00aa00bb00bb00,0xaa00aa00ff00aa00,0xaa00aa00ffffaa00,0xaa00ff000000ff00],[0xaaaa0000ffaa0000,0xaaaaaaaaaa000000,0xaaff0000ffff0000,0xaaffaaaaffffaaaa,0xbb00bb00aa00aa00,0xbb33bb33aa00aa00,0xccccccccaaaaaaaa,0xccffccff88aa88aa,0xeeffeeffaaaaaaaa,0xf000000000000000,0xf000f000a000a000,0xf0f0000000f00000,0xf0f00000fafaaaaa,0xf0ff00ff00000000,0xf5005500f5005500,0xf5f05500f5f05500],[0xfa00aa00fa00aa00,0xfaaaaaaafaaaaaaa,0xfaf0aa00faf0aa00,0xfafaaaaa00000000,0xfafaaaaaaaaaaaaa,0xfafaaaaaf0f00000,0xffffffff0f00ff00,0xfcfcfcfcecececec,0xf0f0f0f0e0e0e0e0,0xff00aa00aa00aa00,0xff00ff0011001100,0xff00ff00aa00ff00,0xffaaaaaaaaaaaaaa,0xffaaaaaaff000000,0xffaaffaaaaaaffaa,0xffffaa00aa00aa00],[0xffffaaaaaaffaaaa,0xffffffff55ff0000,0xffffffff88aa88aa,0xffffffffaa00ff00,0xffffffffaaff0000,0xffffffffee00ee00,0x33003300,0xff00ff00ff00,0x1100110011001100,0xddddddddcccccccc,0x88888888aaaaaaaa,0x88aa88aa88aa88aa,0xeecceecceecceecc,0xaaaa000000000000,0xeeeeeeeecccccccc,0xaaff0000aaff0000],[0xbbaabbaabbaabbaa,0xbbbbbbbbaaaaaaaa,0xcc00cc00ff00ff00,0xccffccff00000000,0xdddddddd00000000,0xffff000000ff0000,0xffffffff33003300]]
def stop_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],[64,65,66,67,68,69,70,71,72,73,74,75,76,77,312,78],[79,80,81,307,82,83,84,304,305,85,359,333,86,87,88,301],[303,417,89,308,309,400,90,415,91,92,93,94,95,96,300,302],[306,395,347,350,356,357,326,412,97,98,99,100,101,324,346,354],[406,342,310,314,315,369,317,316,329,102,331,353,387,409,371,367],[373,405,103,104,105,325,361,407,418,401,313,403,318,388,416,420],[328,327,335,337,414,410,106,107,423,475,477,507,552,108,109,110],[348,344,362,343,386,311,320,321,319,390,402,419,334,340,330,345],[355,382,384,385,411,360,366,408,111,438,440,433,500,493,112,538],[113,114,115,116,117,363,118,119,341,380,397,389,339,394,349,393],[352,358,413,383,120,364,374,372,404,375,377,422,711,514,437,485],[530,121,551,698,122,123,365,124,322,391,392,336,338,332,351,396],[376,125,661,692,126,127,494,463,486,128,424]]
def stop_d_5 : List (List Nat) := decS stop_W 10 [0x1db6c67031d5d6a6,0x9602ac0a09896703,0xac7c4896702ac098,0x9695aa021bb69602,0x504a210a69602ac0,0xe5d64401c26e9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 14 [0xdf33990df990df2,0xe8de0df88990df99,2003055]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 10 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := decS stop_W 32 [0x694977031096afa7,0x1c262949603210a,0xd5ad77031096a997,0x3210964d70321490,0x6a6701914696a770,0x314696c77019109,0x96c7703b91296c77,0x77031096c6703612,0x3109eb67031469eb,0x398970321e98c670,0x3109ba897702109,0xb897aa0314ba8977,0x109bb8970210a09b,0x970217c4bb897702,0xc409896aa0214bb8,0x97026f5d6b89602a,0x402d6970321406d6,0x77021c9396970321,0x9396970214293969,0x70210a3969770210,0x14e96973214e9696,50]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 10) (nx := stop_x_5) (decHints stop_P 107 [0x7c881fbbbb7633f2,0x4e6027e87c0e882f,0x27266263e266886c,0x86c282663e28842f,0x2f243f2282233228,0x43f8c1f24c2c1f25,0xc5e821f21f0e80e3,0xc1e8387c0e852f84,0xc8e821f7c21f7c87,0x6688008bb3223887]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 32 [0x9ba6970321e9696,0x9670314ba6977031,0x2116d69702109bb6,0x9770219109697703,0xd109696aa0321096,0x70300d1096970300,0x74d697703216b697,0x32f2d1469770321,0x910a69704a214696,0xad60321406d6032b,0x3210902d6032146,0x990d6703210902d7,0x321410d90d702143,0x903d703210903d60,0x70261e9396703210,0xa0939670261db39,0xc97702610a397021,0x361ba29770313d21,0x61e96032b91e9670,0xe9604a261e9603d9,206122]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 10) (nx := stop_x_5) (decHints stop_P 142 [0x6c37f4c4c880026c,0x260e353f83232327,0x6726227d1f22d1f2,0x281f223327668bb6,0x3bb726688ee0df88,0x661e825c6688320e,0xbb6c66882282e288,0x800882668872e23e,0x3ebb338847f8847f,0x88205cbb8bbbb1e8,0x2f886600886630e2,0x386600888]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := decS stop_W 32 [0x325e9603257ade96,0xdba77061bbba601c,0x361dbba77036120,0xd4ba50310a09ba67,0xbbb606ac4ba5068a,0x67aa0261bb70261d,0x22c1db7026ac420d,0x1db7032b91db6703,0x7021961db77032b9,0x126d770300d61db7,0x670326116d770326,0xa0b30d770263c30d,0x703260b30d703260,0x84d09673260b30d6,0x9773210b0960321,0x3217c09703210a7c,0xa097021910a09670,0xd10a096aa03210,0x1097032136d09603,0x3223d1097703294d,112]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 10) (nx := stop_x_5) (decHints stop_P 193 [0x270e2775e882f1e8,0x798bb72bb266263e,0xb7bb7974e9774e97,0x7781ebb5e978787b,0x78781e21f88774e8,0x2e2339e878787878,0xb0b1e8337c822d1f,0xe821f777c388380,0xc242f6630e29e87c,0x230e2883e2880266,0x2664bbb336630e63,0xc5c4b6688223230e,0x4bbb8663376226c5,0x5c726282725c64b6,0x82230e2326688662,2303592]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := decS stop_W 25 [0x217c6b67026ac096,0x1d5d7026f5d6b503,0x46032149ad670326,0x300d17c460321aad,0x26ac4602b9a4d450,0x9645046dd9645aa0,0x54501ca0d64501cd,0xc772610b3c603e5d,0xa02613c77ca02613,0x3c67ca2613c6a1dc,0x2b9156d67026b1d,0x617c77ca32610b77,0xa6032b910a67032,0xca032610a704a261,0xaa032610a7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 10) (nx := stop_x_5) (decHints stop_P 209 [0xe70e8387c8873388,0x23853f34b3352f80,0xb0e81e4b661e4b1e,0x84bae84b4bae84b4,0x21f21f7c4b84b84b,0x64b664b4b3333f7c,0xe64b4b33bb665c0e,0x866776625c25cbb0,0x1e7871e8de388668,0x30e81e72e82e71e8,0x4c0e80b80b2e834b,0x4c721f4c4b34b383,0x5e91e85e91ebb887,0xc21f14fe8be91ebb,0xf821f11fe821f4c4,0x821f4c4c21f2e892,0x992f83e95e85e91e,0x2e232e234e21e8ee,0x630e28822324b223,0x88fe0df8881f26,614]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 121 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := decS stop_W 32 [0x6afa80321469b4d7,0x326109fa8703614,0x14fa7038bc14fa77,0x32148966d7032b9,0x6949703210989497,0x7732146949703214,0x1294970261293949,0x4a2612949703d96,0xa294977326129497,0x1c3252949703252,0xe94970326110d497,0x9701c26449603261,0x2614bad7032610a4,0x1b7021439891b703,0x21490d1b70321469,0xa1b70cad2641b603,0x32614dad7032610,0x6a9980314096a997,0x32148c997703614,0x9998703261c9998,0x32b914997703261]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 696 [0x22e1f81e234f24f2,0x323fb28262624b4b,0x33f6906026688323,0x3f36263ff81dfbb6,0x7bb062062e0bb3,0xb36380f63fb380e3,0xb6633664c4c6383f,0xe24b0e273f5c26f,0x86688228825cfb28,0x625c5c4e257f5c28,0x881e6882282e2886,0x224b280e24b2a5f2,0x24b4b22bb62280f6,0xe200242f3267f82,0x4e2881e688fb0e28,0x6883230e230234b3,0x2e844f7c0e838636,0x28fb3e8fb800887c,0x802000e200b5f0,0x82e277fdd2660088,0x8843f88228822fb2,0x8020e00e20026600,0x7a9f380032008820,0x7c8388380e380e38,0xe843f7e87c0e8bbf,0x8800882234e26c25,0x2e01e28282006632,0x7f822b9f822b5f02,0x1e08800208822027,0xf21f1e8c5f21fce8,0x8ec1e80b80b0e854,0xc21f02fe843f04fe,0x4b282001e821f4c4,0x4b4b22bb022e01e2,0x88242f2202d5f822,0x3082e020e0880020,0x3b66200290b0b903,0x4c1e385b5b86fb0e,0x4b083f4b81e6334c,0x4b84e4b84b8804b0,0x2e24b2bb4b4bbb4b,0xb4b24b262624b24b,0xe200660e4b21e024,0x80021e024e04b282,0x80b0e88e06e80e08,0x1e81e01e8080880b,0x232ce080e03e85e0,0x4b2026e04b24b26c,0x23e022e04b4b20,0x634b64b090b0b92,0x4b6605b5b063b3b6,0xe20e64b0e64b64b,0x3e6bbbb6606060bb,0x1bbb652fbb3e6bb,0x3773bb652f6963b0,0xfb874c1b881b2332,0x7664c66776684c,0x2bb652f725c0e05c,0xb86fb26621e1b233,0x6670e61b1b668fbf,59131]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 32 [0x2a499704a2614997,0xd604a26476d60385,0x61486d603212d433,0xd70325151db0d702,0x46acb70325122db0,0x7026142bcb701961,0xd14cb709c2511acb,0x709c2614cb703232,0x11acc742d32514cb,0x219511acc802195,0x14cc80219614cc77,0x325914cc7702196,0x96d642d032514cc8,0x3b3251496d732514,0x6aea60321409a6d7,0xa80314ebea601914,0x1469ea870321489e,0x70321452dea77032,0x10a4ea703210b4ea,0x3d60364eb43d6032,0x4d6443d6026453d4,60]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 596 [0xfb2662fb88fb2662,0x1ffb4c1e68fbfb86,0x6fb663b3b664cfb7,0xdf770b777c7c770e,0x8fe80bce8777c0f0,0xea898892e89884b0,0xa9e01e1b1e05e1b5,0x1e6de0a2e1b5e01e,0x63b63b6690b90b99,0xe61e906fe61e9696,0x787866772284c789,0x3b0786677223e00e,0x4b3b9090608093b,0x98bba1e09900903b,0xe9aa99669dd091e0,0x9dd990099c9f9982,0x81c0df61ea0e9a0e,0xdf8aa8aa8bb4ea66,0x280e3a90df2881c0,0xaa69669233298892,0x8a90df6aa9900996,0x8a90df699bbbb886,0xbbbb4e81e9aa9966,0xe82288a90df81e98,0x870e866778700995,0x1f0df882cea0df4e,0xb73b98b8b9600677,0x6605b3b3b5b773b4,0x2c72c2c882c77880,0x27780f8980e2c8,0x700720021b881b2,0xc787878770220033,0x1e99e01e91e8022,0xa2e01e95e01ea5e,0x3ae0a1e982c2c8be,0x4b363b90df23a2f2,0x3b63b1e64b4b34e2,0x1b4b1b13fe6bb7e6,0xbbabba4b1b4b1b4b,0xe2be65e200e209e2,0xb8a1bbbbb1b1e2a6,0x5c5c3bbabba81b81,0xe2002e287ffa0df2,0xe8bb22a0e2a7661,0x22a2e2001e2aa1e6,0xf22aa1e68822aa66,0x2233200a2f32b90d,0x664b4b2234b36323,0x1b1b91b1b95e21e0,0x23e1bce07e204fe0,0xe03e2de01e25e05e,0x3e1b1e05e24e02b,0xbfe01e21e01e21e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 32 [0x14d4d70614ebead6,0x385914d4d7038bc,0x964d80321409b6d7,0x3261464d87032146,0x6a7703214696a870,0x914096a601961429,0x46a770321096a701,0x196146a7036162d,0x46a73b0196146a77,0x3b9146c672d0361,0x6146c6703b9146c7,0x146c67036146c703,0xb670359146c70359,0x61439eb6061453de,0x614eb6031409eb60,0x4eb6703614eb7019,0x33a214c6d70363d6,0x14fad603214c6d60,0x8c670321f98c7032,0x2b9148c60320bd4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 829 [0x5e09ce03e91e6090,0x9e01e61e07e62e06,0x2009023e0600202,0xb3e06002024e0a76,0x5f64b0e0a7602001,0x64b364b6397f34be,0xe61b1b65c664b4e,0xbb80f6d1f664f3bb,0x64f30964b6d1f620,0x60bb653f266334b7,0xb600908062e06806,0x6006600908066004,0x63b63b3b0bfe60e0,0x5e1b0e681f2e6a9e,0x1f65c663622661ea,0x86cbfcbf6c671e6d,0x2233f652f0e681f,0xa00220e066063e02,0x6866002bbb3b3b0,0xe0600e681f3e680e,0x94b53f3e60889890,0x93b0991e09966898,0x5d9a3e98686bba3b,0x90e090903b4b3b00,0x1b3e23b3b0e60e09,0x3b2b2b3b3b22001e,0xe27e62621e63e23b,0x1ea1e2a227e1b04f,0x80e2a7f223e62626,0xb81b8892f292f0e2,0xe28a8abb82f27281,0xfe27e60e26221e63,0x91b91b1b91b1b904,0x26261e2b1e29221b,0xf0e280e2a7f223e6,0xe27289898874f274,0x63e22ba2babb82f3,0x4fe25e60e26221e,0x261ea1e2a2e25e1b,0x70e22f0df221e626,0x972728771b7270e2,0x1b1e204fe022877a,0xe01e21e07e27e03e,0x1b91b991b990e023,0xb91b991b991b91b9,0xb2b1b1e2b1b91b91,0x1b1b91e2b90900e1,0x1b1b91e81b81e1b9,0x7e22e1b91b91b1b9,0xe2f5fbe2a6e2be6,0x3b3e092e01ea7e1b,0x62e05b005b1e03b0,0x8fe03e91e61e0be,0x80e020080e2f5f22,0xabb31f3e20089898,0xbe204fe0202ba2b,0xe03e1b4e01b2e21e,0x3bb0e3700236bb35,0xfbb3f0df334b36c,0x36c34b3bb7763372,0x4b663e4b634b3636,0xe64b4bcb4b4b3cb3,0x4b3634b636363630,0xb6bb9e4b664b3636,0x321e4b6bb6bb64b4,0x232321e30e27e323,0x9766732323232323,0xe31e2b676767675e,0x3384f38338800221,0xdf2e31b3e383e322,0xba1ba1b1e7de32c0,0xe31e21ea5e781b81,0x62e32321e306f1b0,0x21e1b1e602fe21e3,124542]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 32 [0xa2148c60328148c7,0x53d6032a4d48c605,0x3214698980263d64,0x8980214093989770,0x261c989870261439,0x97031409ba897703,0x9bb89702616bd6d8,0x3216b0989702140,0x989803217c409898,0x9140989703210a40,0x8aa0321409898021,0x4098977032140989,0x3210a098970300d1,0x9897703261098980,0x3214e4d897703210,0x48970321473d8970,0x32b91489703217c,0x148977032b914898,0xca03261489804a26,0x14897aa032614898,0xaa0321489740d032,0x70261439698]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 603 [0x1b77323266737377,0x4c70e61ea74c81b8,0xa1e702fe3203fe36,0x383e31ea5e71e81e,0x1e78702fe306fa3e,0x1e21ea5e71e81ea,0xb1b0b1b1b00b00b0,0xb2e25e05e27e01b0,0x25c2d9f3ce023e01,0x1b4b4b93f84b1b4b,0x1b4b1b1b4b1b4b1e,0x894f1b4c3e1b4b1e,0xb1b94f088a3f1b1b,0xb2bb6605c5c2e9f4,0x1e62622aa22a4f2b,0xb2c4f2b4fa21b0e2,0xb324b84b84baa1b1,0xf4b824b221e622e4,0xe26620e00e4b341d,0x7f33224b24b22dd3,0x24b2266223216f2b,0xb0e2661b1bdbf1ba,0x9f24b2d7f2c7f221,0x2e24b4b66b2f24bf,0xb25c2e25c4b0e24b,0x4b2226f4b4b664b4,0xb4b23224bb7fbb5c,0xe6a766e7f6bb6bb4,0x1b65c6a65c1e61b4,0xb4f5c22ebf64b60e,0xc226c2325c0e2c7f,0x76622fbf25cf7f25,0x25c25ca2621b2e2a,0x226f4baa661b1b66,0x220e4b3bb662e4b2,0xe5c4b16fbb5c1e4b,0x236f0e4bbb4b4b20,0x35c5c0af5c4b22dd,0x22ddd7fc4f5c2e28,0x5c8894f4f0df6c6c,0xe2aa26c26c22885c,0x6882fba224b001b2,0x2e24b4b24b24baa6,0x64b4b2fb2fb4b21b,0x22f9f24b4b24b4b6,0x5c4b24b0e24b4b66,0xb4b2fb4b4b1b1b5c,0xe262f25c20e4bbb4,0x20ea31e62fb1e1b1,0x622fb2a0e22e1b4e,0xf2dd224b5c223aa6,0xea1e62fb1e81e2d5,0xa0aa5f0dfa884e21,0x8faa1e622fb2020,0x1e4b03e246f201e2,0x1b4b4b1e24b4b2e2,0x5c5c22000e4bbb1b,0xc1b1b884c4c6e2aa,0xf31b8a3f221eafb5,0x84b84cb3f56]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 32 [0x1439697021439696,0x69803214c9697702,0x321c9697703261c9,0x9697032142969770,0x321409697703212,0x969870321409698,0x7032109696703261,0x14f9697703210969,0x97703214f9698032,0x321f969773214f96,0x469803210a469770,0x294d1469870322c1,0x698032da14697703,0x2b9146977032da14,0x6987032b91469803,0x2191469670219614,0x1469870219146970,0x40d0321469770328,0xa6967032610a698,0xd7703210a6970321,52827138]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 795 [0xfbb9e4bbb0cfe4b,0xb2e4b66f84c8bb82,0xf20fbb20fbb1e4bb,0x8fb0e4c1b8856fd4,0x4c66f4c84c84b84b,0xbb4cbb84b84b4cfb,0x33223224b886f0df,0x624b4b22e1f4b1e2,0xb23326c2fb24b262,0xe4fe4fd71df664b4,0xe3220e30cf3234b,0xdf4b1e36c0e3e4f,0x226c3223877b3f7f,0x73634b380e3006c3,0xcfb23236c22834b3,0xb336c0036c7766f6,0xfb774c4c4b33fb3f,0x24bb2f24b2233fb3,0x6224b24b2e24b366,0xc2fb2332bb62280f,0xb24b262624b24b26,0x23664b4b6c2e4f24,0x4b23306c26c318f7,0x4b662e4bb2f4b4b2,0x21af624b24b0e24e,0xc21cf24b76f4bbb6,0x4b4b6bb9e4b664b6,0xd1f331e4b6bb6bb6,0x2f28f0e25c832af,0xb56ffa0df1e6c0e3,0x6bbfa0df86f84b84,0x4b6c0e24b84b86bb,0x2624b282e20026c2,0x822fb28232824b26,0xe20032f4f2881e68,0xc386366883238f32,0xb6c33fbfb22006c6,0x288fb37f4c4c2cff,0x30022b2f24b324b2,0x4b34b373734b34b3,0x3734b34b342f36c3,0xb4b2236c34b34b36,0x262af80f230e2774,0xb224b280fbb80f33,0xe24b6e20024b1b1,0x4b4b24b24be1f24b,0xdf4b2bb62280f622,0x1f36c221e64b28f0,0x8f22a5f4c31f7fbe,0x231b881b0e262f24,0x82e24b3e2a8331e6,0xf6228824b826c0e2,0x4b2fb2332bb62280,0x2382f76c3e4f2366,0x7667653f3786f660,0xbb4b771e4bbb67bb,0x7670e6bb4bbb664b,0xfbb4b7672e67676,0xb4b664b4bbbbb4b2,0x62ebb0e4b84b84bb,0xe7637f1e686f76bb,0x7fb8774b7fb4c4c0,0xbfb2e676780f77bb,0x30e24b4b1e23e4bb,0xb60ebb4bbb3e4b32,0x3e4f1e24b4b34b6b,0x2e4bb2f4b4b3348f,0x2e4b04b4b3034b77,0x34b34b4b373734b3,0xe4b774b342f36c4b,0xb7bb7bb74b4b7bb9,0x62f348f003e4f1e4,0xf3c0df1e36c33e4f,0x330e79f0df334bd4,0xe0342f4b333c0df7,0x4b2a5f0e290b0b94,0x1e0a5b5ba03b3b02,0xe820080e257f22,62]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 32 [0x490d6703261402d8,0xd603261490d73261,0x321490d70321490,0xe6d6032814e6d77a,0x26143952d703214,0x403d7032140952d7,0x703261403d803261,0x4f4d803251e91bd7,0x261c93970328bc1,0x980282d614293987,0x1429398702614293,0x770261293977a026,0x1e93970261410d39,0x602614c0d3970325,0x1420d3970614ba39,0x3967026109397026,0x70261f939702616b,0xb4397026162d4397,0x702610a439702610,0x9143967a02da1439,0x702b91439702b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 849 [0x1e2a5f203af02300,0x4b4b600600221e1b,0x1b60066e2006e200,0x20660660e020023e,0x3b3b6e090b0b91e,0xe20e02020e05b5b0,0x1b1b21b1b202201,0xb4b7e02027e01b1b,0x1b881b2c1f6c204,0xa24b21e01b282be,0xf4b1baf0df4b1b5e,0x20e022e0a00fe083,0x1b4b1b4b4b3cf24b,0x3737722e04b4e04b,0xbb1b81b773232667,0x3326bb70e61ea7bb,0x3232321e30e27e32,0x1b76673232323232,0x67676781b81ba1ba,0x1e80b4b4b0b1ea67,0x91b1b91e1b90b0b9,0x1b2b2b99001b2b0e,0xaf25c22995e1b0e8,0x5c0e2a4e2a766224,0x2002aa1e61e1b0e2,0x4b280f23b290b0b9,0x3b5b5b3b63b3b63b,0x82280e25af220220,0x80f205f236672268,0xdf008200288fb82,0xf8db88027c01e80b,0xbc89002602e80b0d,0xb87c4e8cbf8331e8,0xb88cbf884ba3f4b4,0x1e81b4b0e8b3f4b4,0x8fb7c007c7c8866f,0x4c4c7cfbfb7c5b3e,0xbb330e4b0b4b0b88,0x4b4b1b90b0b90e4b,0x4b81b1b891b1b91b,0xdbdb8bb0e4b84c4b,0x88fb008200288fb,0xb8844f4e8fb0dbdb,0xb99002b2b4b0b4b0,0xb4b1b90b0b91b881,0x882b80e91b1b91b4,0xb991b1b1e90e2bbb,0x2b0e91e1b2b1b1e2,0x91b991b91b91b91e,0xb1b91b91b91b91b9,0xb91b1b91e81e1b91,0xb4b0b2e1b91b91b1,0x4baa1b1b001ba4b0,0xb90b0b94b4b0e87c,0x7c81b1b91b1b91e1,0xcbf830e8385e1b88,0x88cbf8858f87c4e8,0xb56f4b4b894f8cbf,0x4b03e4b81e4b884,0xb4e4b87e4bbb4b4b,0xbbb8e4b2e8bb0e8b,0x8820fbb20fbb9e4,0x844f4c87c0e8fb80,0xb0b2b2b884c88fb8,0x4c3e9002b2b4b0b4,0x1b4b4b1b90b0b94c,0x2bbb81b1b891b1b9,0x4b0b47f2b2b20f0e,0x4b81b1b001ba4b0b,0x887c881b4b884b7c,0x91b1b91e1b90b0b9,0x4b0b4b0b1e4b7e1b,0x93f4b84e4bbb000e,0xa3f8bb820fbb1e4b,0x1e4b1b890b0b97c8,0x4b1b881b91b1b91b,0xb84b4b2e1b4bbb0e,0x1b83f4b1b4b6e1b4,0xe1b32e1ba1b1ea1b,0xcfe1b1e89e1b1ea4,0x4c3e8a8afb833880,0x1e81b81b8fb884c8,0x6b6b1b6b1b6b4b4c]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 32 [0x143980205d614397,0x980d961439670286,0x26143977025b6143,0x9740d0261439703a,0x2614397ca026143,0x397d0d02614397aa,0x2610a39672d02614,0x14dc803251e9dc70,0x32b91f6d7032859,0x9c977032630dc977,0x3282d14c97703210,0xcc970313d214c970,0x2610a0bc98702613,0xc977032610bc9803,0x32610ac97732610b,0x61c977032b91c970,0x77032861c9870219,0x3261c97033a261c9,0x87ca03261c9840d0,0x1c98a1dca03261c9,0xca3261c977a70326,7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 713 [0xbb4b0b4b0b004b4b,0x4b4b0e6b1b6b1b4b,0x1b4b1bbb4b0b90b9,0xbb4b4b91b1b90e4b,0x97e2b91b6bbb1bbb,0xb91e2b992b2b0e90,0xb2b96bbbbb6b92b2,0x2b2b9bb2b91e6b92,0xb92b92b92b0e92b9,0x92b9bb6bbb6b92b2,0x2b2b96b1bbb6b2b,0x96b6b4b0b4b0b990,0x90b90e2bbb7c6b1e,0xf4b1b4b1b6b1b0b,0xb6b6b1b1b91b94b2,0xb0b4b0b4bbb1e4b1,0xb6b1b6b1b6b6b0e4,0xe4b6b0b90b9bb0e4,0xbbb0e4b1b4b6b1b0,0x1b1ba4b4b1b91b9b,0xe6b4b0b4b0b1b1b3,0xb90b91e1b4b6b4b0,0x1ba0e1b91b95e1b0,0x6b6b4b0b4b0baa2e,0x90b93e1b6b4b6b4b,0xb94c3e1b4c0e1b0b,0xb99002b2b0e1b91,0x1b6b1b6b6b4b0b4b,0x1b0b90b90e2bbb6b,0x991b91b0e94b1b4b,0x4b0b2b2b99001b2b,0x90b93e1b3e6b4b0b,0x991b91b0e95e1b0b,0x4bbb4b4b04b06e4b,0xb6b6bbb1e4b93fae,0xbb8e4b6b6ba3f7cb,0xb0086bbb6bbb9e4b,0x1e8fb0082002336,0xbdb0e8fbdbdb02db,0xe2bcbcfb0066088d,0xb6b62f325c296f84,0xe26b0e2663230e26,0xe288f78f0e268f80,0x6630e2326b6b4b30,0xe215f5c0e28264e2,0x66b6b3230e2b2f30,0x4b262a2f4b4e26,0xe5f4b6e6334b4b22,0x66af624b266004b6,0xb228233bb0e61b1b,0x260e268f6b227af6,0x25f5c22c3fa6f226,0x26b6bb2f3224b322,0xfc08f2230e266232,0x78ffc0e205c5c8af,0xe2c2f220c2f05c5c,0x25f8215f2288f6b0,0x326632326b6b2200,0xf224b4b229af4b22,0x8f0b2f4b26002b2,0x66324b4b0e232202,0x62f30e25c0e284e2,0xe622663230e26b6b,0x360e6b0066006605,0xaf05c66876872e63,0xb3003306360e3626,0x36336bbb00d80dfb,0xe2bf0df4b4e2660e,0x221e61e24b24b4b1,0x98f2208f0c2f2a6f,0x4b36f0cf0df2208f,0xb6b32c2f2c3f84e2,0x226632326]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := decS stop_W 32 [0x42bd770326b1dc97,0x770326107d703261,0x913bd77032b9115d,0x70325914bd770325,0x2146bd6032145bd6,0xa9703252a417d703,0x8bc14a9703614c0d,0x4a977038614a9803,0x38fb14a97038591,0xbc1a9703852a4a97,0x70326147bd7033a8,0x1e97977032b91e0d,0x7705a2b917970325,0x1e927d7703d95179,0xd770325127d70325,0x25161d7703259161,0x9732614e9297705a,0x2610929803614ba2,0x298032b914297703,0x9614297032f2d614,0x4a261429703d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 634 [0x2fc0e27af80e26b2,0x30e2326b6b9af30e,0xb63290b0b3002266,0xb5b5b303b3b02334,0x4b4b1e060e31e04,0x6c23e06b6b6c28e,0x7d325c296f85e20e,0x22663230e26b6b,0x1e00e23e0324e082,0x8e07e26632323d32,0xb1b95e01e21e01e2,0xe05e200fe01b1b91,0x1e95e01e21e01e2b,0x76b0b0b2b7337de0,0x2b8b8b2b72b70b0b,0x3b3b72b72b773773,0xb2b21e023b3b0600,0xe024e06002023e02,0xe06bb603b6200760,0xe076022e06002021,0xf06022e06002021,0xdf0df0e70020f692,0x2b2b2e74c0e782b7,0x607bb0e060e060e7,0x3200290b0b0e31e0,0x2204b5b5b363b3b,0x223366334b4b6363,0x83387886d33fb383,0xf833033db3038773,0x32002b6f6b33a9,0x235b5b033db30227,0x387881e320e38838,0x73838fb87701f383,0xe80077007701e27,0x272b77881e677227,0x820026b886bfc82,0x88db02db0dbdb5c0,0xfc800dbdb221e8db,0xfb81e0221e8fb0e8,0xb2e80020fb81e088,0x6b0202088fc800f,0xb1e08082e020206b,0x6b92f1f1e61e06b6,0x6622a2b2ba1e296b,0xf022726b6b22f1f2,0x1e21b36b3236c3f1,0x6b2232e2a3836363,0x202022326630e26b,0x2b060602020906b0,0x621e00e6b023e080,0x61e21e6b2fb8000e,0x22fb2281e2a88a1e,0x1e622001e6b9d86b,136]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := decS stop_W 32 [0x14298ca032614298,0xca32614297aa0326,0x142970328bd14297,0x326b91298032f0d,0x437d77032b912977,0xd03261437d803261,0x77a032da1410d872,0x1410d8021961410d,0x70326110d7ca0326,0x451d8021961451d7,0x5147de973b021961,0x14e9732614e96032,0x977032614e980326,0x325914e96732614e,0x2d1e970325914e97,0x3259bd1e9703259,0x261e9603259b1e97,0x91e96703261e9703,0xe9703d951e960325,0x35a251e97034a251,0x32614abd70]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 787 [0xa3360e23200e2032,0xb32366326b6b0022,0xa3db363631e21b3d,0xb1b2db6630e232e2,0xa8dba1e61e21b6bd,0x4f01e2030e2db2e2,0x74c4c2e283226c37,0xb323227736c3392f,0xb363b3b3200290b0,0xb6b223202e20a5b5,0xcf22322026630e26,0x7600698b8b7673,0x76766066063b3b69,0x264b663364bbb6b6,0x2300230830e23302,0x27734b1e34c4ccb0,0x6600698b8b0e72,0x872c7079073b3b76,0x2c76dd878873371e,0xbaaf81edb82edbdd,0xdb2002b6f6bdbd,0x228803db08dbdd,0xe21e860061e21e6b,0x23e6b60066e2006,0xb96e0660660e020,0xb5ba03b3b01e290b,0x6b26b20e020200a5,0x2020082821e01e2,0x221e06b6b06b6b0e,0xf20020020e0885e0,0x6b330e6b3e00e2f4,0x80300e638f33e200,0x2db6bdb6b0022833,0x3e2db8db86006002,0x1e6b60066e200200,0xb1b6e060633e2002,0x200a8dba5e01b6bd,0x32325e032320e020,0x320dbdb1e020200,0xdb086b0dbdb3e022,0x2dbdb86b1e2db0,0xb3086b86b6b006b2,0xdb81edb6bdb86b0d,0xdb8db00ef0df2002,0x309b9b880db30db8,0x720026b6b223db03,0xdb330336b36b300,0x26c6c26b886b36b,0x6b6b21e08fcfc81e,0x44f86bb9f86b1e02,0xc0e020088220bfe0,0x8ffb20086b86b4c4,0xc83e02cffb6c2fba,0x5e0db8db6b20fc8f,0xe023321e0dbfbdb8,0x23a8f25e086b86b1,0xe0db8db6bde084f3,0xb666b5e0dbfbdb85,0x5e0b5f6e086b86b6,0xfb8db0db6e06fb68,0x6b8b6f86bbbf886b,0xb088277f8202026b,0xc08dbdb03db0220f,0x820e86b86bdbdb0f,0x80fb00e808020a8f,0x1e2dbdb02db033fb,0xb003b3b2e090b0b9,0x3e06b6b4e05b5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := decS stop_W 32 [0x71d7032f0d14a2d7,0x591471d70325911a,0xd7703259171d7032,0x251bbd6702195171,0x57d6032514cbd703,0xd60326157d603214,0x616b67d60614badb,0xbbba60361467d603,0x70361420dba70614,0x9614ba67036109ba,0x4ba7aa03614ba701,0xd603614ebd670361,0x1420dbb702616bd6,0xbb77026109bb7026,0x2610920d8aa02614,0x7aa03261420d8703,0x6109db80326109db,0xdb8032614db77032,0x703261db77032614,0x1d47b703261426d7,12892]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 852 [0xe21b6bdb1b2e2db2,0xa0e2db4e21ea1e61,0x2261e2830e23aa66,0x1b22003266822db3,0x30600620021b6bdb,0x23231e2322022003,0xe3fb221e0226630e,0xe7fb1e6223863770,0x66967761e9667fc0,0x966967761e866779,0x9767697672b2e66e,0xb03301e2b6969696,0x3b92cbcb29b0b0b9,0x92b033065b5b693b,0xe2aee2aee22b2b0e,0x6b4b1b6b4b1b1e61,0xba4ba7e66b1b6b1b,0x3e27e1b1e606fe24,0xe6961e4b7e61e24b,0x97271df0e970e690,0xfe692e697973e60e,0xe21e60e01e61e90c,0x20220be206603e61,0x2e06b6b06b2ebb1e,0xe60e21e0bbbb0022,0x209e206603e61e21,0x2b2b92b2b91e202,0x602b2b00222e092b,0xe21e61e21e61e23e,0x20e1b735f1ba1b71,0xb4e2b8f9e2a7a73e,0x2e245f25e61e21e1,0x2a2b2ba1e291b1b9,0x22a21e1b0e245f0e,0x2b8f80e20e6226aa,0x2826b6b071df245f,0x2e622bb02f0e2c4f,0x665b1e63b63b3e69,0x97e67e98e69ce65b,0x91b91e1b3e25e61e,0xb4f3e2b4f0e2a21b,0x23e626222ba2b0ea,0xb6bf1f2f1f0e280e,0xb18f3e2726b96b96,0xe204fe0222ba2bab,0xb1b91b1b91e21e09,0xf6b86b4b24b2ce01,0x20226b4b6b6be81d,0xe2300fe21e83e620,0x65e26b4b6b4b1e64,0xb1bbaf1ba4b3a31e,0xb1e232dd2aa66001,0xe2dd2e21e61e21e1,0x34cf6b323221b1b0,0x1e26b26b26323223,0x2dd255f2b8f62276,0x6f30e2d7f262caf3,0x6221b1bdaf1ba227,0xe255f0e2a34b3aa6,0xf0e23e1b1e2355f2,0x5c0e21e6c7f3e2c7,0xfb226c220dd45f02,0xb26c0e26c0e200e2,0x26b6b26ccaf84e24,0x1df3e4f2666c2826,0x6c226c23071dfb7,0xb26c20290b0b9220,0x2005b5b063b3b604,0x26b6b226c282e202,0xc2232320666c2326,0x58f6c222e06c0326,0xffaf26c6c336ceaf,0x22886ca71df6c25c,0x290b0b9000e24b0,0x4b5b5b363b3b620,0x4b21b1b2e9f22022,0xe99b99b4b4b6622,0x332b8b8b2b1e77e3,0x2b2b770e32b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := decS stop_W 32 [0x28547b8032ec47b6,0xb7fc032547b74b03,0x3254fbd6703254c7,0x5d70325c1d425d70,0x63c430d6fc032542,0xd703260b430d702,0x210b4097ca032643,0x409703217c409703,0x3277d1409703210a,0x409603287d140970,0x6032610a097026ac,0x322c109703210a09,0x10977032da109770,0x70219610977032b9,0xb610987032861098,0x7033a26109770325,0x26109840d0326109,0x7a7032610987aa03,0x1097a1d703261098,0x32610a6b770300d6,0x219616b60]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 771 [0xb03fe35e1b1e75e3,0x9b99771ea5e75e31,0xb3e74e32b3e399b9,0x331e8338b2b8b0e2,0x8772e3fb8383386b,0xe31e81ea1e76e30e,0x99b1ea5e75e3a03f,0xb4b2b1e77e30e99b,0x2b2b770e32b332b4,0x4e32b3e399b99b99,0x2334b2b4b0e2b3e7,0x1e1b1e61e23e1b1e,0x21ea3e66e268fde2,0xf222e1b91b91e65e,0x3e288f78f3e24b8a,0x62230e2a4b4ba1e6,0xe21b91b91e1baa1e,0x4ba4b0ea5e63e234,0xc0e2b2f5c0e236e2,0x1b1b22aa662215f5,0x2f7f624b0e2aa1e6,0xf22b2f26f25c2a0e,0xa661b1b223a6620a,0x2323230e24b30e2a,0xa363232323232323,0x65c33a6e66b6b223,0x6bb66227a64b1b1b,0xfb4b62b1e64b691e,0x234b661b1b65c336,0xb0b0e1b6b1b1b662,0x1b71b1b0e381b0b1,0xe1b35f0e1b77d3f7,0x6b36bbaf0e1bdaf0,0x36b3737330e1b0e3,0xb1b81e1b36b6b4cf,0x71b1b1e81b1b7781,0xb271b71bdbf4e1b7,0xb620e01e24b24b24,0xb24b230246f0332b,0x2624b4b24b4b1e24,0x20e4b664b24b2326,0x3a4f62fbf624b26b,0x373834b5c2ebf20e,0x664b2235c34b3836,0xf4b4bb90df4b4bbb,0x4b6e7fbb84b84b93,0x84b86bb6bb6b90df,0x626b6beaf272e24b,0x665af05f0e25c272,0x26b6b226c0e284e2,0xf3af25c282f5f60e,0xaf25c2334e21e657,0x2a7f60e26b6b5cff,0xe622664be4f25c23,0xe6ba71df6006630,0xe65c681f1e6730e6,0x5c27668868bb86f0,0x1e633bbd1f236bb6,0xe66bbb000e3bb62b,0xb4e266bb6334bbb2,0x2624b4b1e2ff0df4,0x4b4b0e24b4b0e24b,0xf5c226c055f221e6,0xc4b2e9f001df221c,0xe2e4f4bd71df3225,0xb66b71df20077261,0x28f0e25c272626b6,0x4b24b200221e61af,0x2bb022e01e2b2f22,0x1e4b1e033224b4b2,0x1e4b1e024b24b0e2,0xb1e021e00e4b21e0,0x4b1e61e062e0be64,0xfe04b0bbbb4b6bbb,0x6e04b2e0601]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := decS stop_W 32 [0xcd616b67032616b7,0x4d770326135d7030,0x32611cd67032617,0x22d1a770325147d7,0x33a2bc11a7021951,0x11a7702195911a70,0x219511a7703281d,0xd77032512cd783d,0xa25150d770325915,0xf977032b91f97705,0x3261e4d7703252a,0x6173d7032513cd67,0x46032614cd477032,0x325197d47325197d,0xd47032593dc1d470,0x2515cd4703252ac1,0xd4602196122d4703,0x3616cd4601961a7,0xb3c470326184d47,0x46ca02613c470261,40574268]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 750 [0x6b0e0200331e2022,0xe20e06b4b6b4b00e,0x4b84b884e04bd9f4,0x1e21e03e20206e20,0x6b6bbb6bbb6b3e0,0xc23e06b6b6c214fe,0x6b6c200335e20e06,0xb1e64b64f0e2721e,0x21e04e22e07e24b4,0x4b4b94b4b91e01e,0xdb08db22dbdb0bfe,0x1edb8800dbdb00db,0x730e030e72c0edb8,0x7870e86632c73800,0x633000e30e63385c,0x70e6336622bb3663,0x30e26687687666b,0x77222b3663232320,0x2c872c0e78788733,0xe3fb321e0227872c,0x21e02236337db770,0x8db30030333e0383,0x80e23db3800770e3,0x30e26b6ba8ffb232,0x8338833882266fb2,0x3e036b2e30e8a9f3,0xb1e2fb2826b6bfb2,0x9ea8db8db22aa66f,0xfea8dbdb89ea1edb,0x26b6bfb20030e208,0x322664bfb0e2fb28,0xb0b96363366360e,0xb5b4b33b3b620023,0xe366334b4b063035,0x31ea1e71e31e802f,0x71e3a2e31ea1e71e,0x381e3a1e3803301e,0xb72cbcb29b0b0b9b,0x2e303a5b5ba73b3,0x5e31ea1e72e3a1e8,0xb1e730b0b390b0b9,0xe32b99332b8b8b2,0x80b0b6b5e32b2b77,0x3a8b8ba1e730b0b3,0xb0202aa770e3a883,0x3b92cbcb29b0b0b9,0x92b022065b5b693b,0x1e02c778002b2b0e,0x62c7664b7678b8b9,0x881e00e82e03b3b0,0xb63b3e695e69de60,0x65e96e65b65b0e63,0x4fe0be21e01e95e,0xee01b1b91b1b91e2,0x34b63397f633636,0x330b0b91e036361e,0xb4b03b3b024b6332,0x221e04b4b1e035b5,0xa2225f5c4e2b2f5c,0x1baa66001b1b4b0e,0xe2661e21e61e21e,0xe24b98f1e2c3fa6f,0xaa4b0ea66221b1b1,0xf04fe23e63e21e1b,0xb0b1b0b1b1b0e27a,0x21ea3e620b20b221,0x1e65e21e1b1e61e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := decS stop_W 32 [0x10b47ca032610b48,0x70326b1d0b477326,0x19610a47032617c4,0x36d4732617cd4602,0x32591b7d4703261,0xd7d146032ecc7d46,0x770359d7d1470359,0x94d14803259e7d14,0x33a28a3d14870326,0x3d1470328a3d1470,0x6032a3d146033a2a,0x3232d1470328cd14,0x147032845d1473b0,0x245d1460355d245d,0x7d1470329cd14603,0x32f7d14603260df,0x8d146032808d147,0x4740d032da147032,0x3218d147aa032da1,0x91470219b91467a0,7348635]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 747 [0x3202000e20c2f08f,0xb6b20e030e215f22,0xfc223a1e031e2006,0xb0b1b22fc3e29af,0x22a8b8ba1e61e21b,0xb02aa1e622321e1b,0xb0b9236f1e202204,0xb63b3b6204b02290,0x261b1b022035b5b4,0x4b4b664b0e24b2,0x7672e6e7f667676,0x6bb670e678b8b95e,0xb6b2e03b3b07bb79,0x7e22e04b61e04bb,0xb91e01e2de01e21e,0x4af22ce01b1b91b1,0x30b0b90200320022,0xba03b3b024b230e2,0xe06b6b0021e035b5,0xa782002033002021,0x77bcbc6b70660a88,0x1e706fe37fb7876b,0xa5e75e31b2e35e1b,0xe1b1e21e602fe21e,0xea1e2a2e25e61e25,0xb771b7270e270e21,0xe2877a0b72721e66,0x26b8660303220202,0x220a8dba6006200,0x694b6203b232af32,0x663232bb62bbbb36,0xea6bb71e62623e1b,0x6360e36366bb3e61,0x34b30e60e6b331b3,0x32263bb3a6623263,0x35e27e1b1e606fe2,0x25e01e21ea7e61e2,0xb91b91e01e21e01e,0x93232de032e25e01,0x6960e9323200892c,0x1b0e626299a6a6aa,0x61ea6bb71e62621e,0xb1bbc1b62626bb3e,0x662626a6cbbb0e66,0xb1e606fe262261ea,0x1ea7e61e238e25e1,0xb91b91b91e606fe2,0xea5e61e236e21b91,0x320e969691b32321,0xa9bb0e9bb1b91b32,0x6fe291b1b9691b6,0x21b91b91b91b91e6,0x32321ea5e61e236e,0xa6bb7632321e1b66,0x1e606fe26bb1e61e,0xea5e61e236e25e1b,0xe21b1b6b6b3e2821,0x2001e64b4b24b280,0xfb2fb2a0e21e1b5e,0x21e1b3e21ea6673f,0x221ea6673ffb200a,0xb1e61b63e1b06fe6,0x61ea6a8e632e61e1,0x6b771b60e6b7676e,0xe6877a68bb70e633,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := decS stop_W 32 [0x28b91480328b9147,0x1470325bb9147703,0xa032b9147aa032b9,0x9146a1d032b91477,0x328db91470328db,0x38d14703238d1467,0x7703223d61487032,0xf2d6147032acd614,0x487032f2d6148032,0xb3d6146703282d61,0x614602b3d61460d9,0x70d9196146048d19,0x196147065d219614,0x40d0219614742d02,0x196147ca02196147,0x47aa02196147fc02,0x219614875d021961,0x73b7021961487a70,0x8d614683d0219614,0x1470c3d286147025,303750]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 806 [0x1e62623e1b663232,0x6bb6fb3e61ea6fb7,0xe6b771b0e3232fb6,0x67fb7a1e30e62620,0xe25e1b3e2fb1e622,0x1ea3e6fb2fb0e2a0,0x200a0e23e1b3e2a3,0x3230e2a31ea3e6fb,0x3230e26b331b6b6b,0xfe2833a6330e634f,0x27226227e1b3e608,0xe27260e21ea7e61e,0x6b771b6b6b667270,0x877a5e680f727262,0x1b91b1b91e608fe2,0x61e235e21b91b91b,0x3230e230e21e2b7e,0x3e230e26b3396b6b,0x222b33a6330e64b3,0x203b24b33602363f,0x3b6b6b0b90b9202e,0x3b03b3b0e02003b0,0x20200e23e03b5b5b,0x200e26b6b0b90b92,0xa63b3b65c2326230,0xf220266022035b5b,0x6fe61e24b230e287,0x91e6961e965f1e90,0xe61e9698e602e61e,0x60b0e90b90b990af,0x6cb66cb661e91e69,0x66002fe61e9698e,0x609901e6961e91e6,0xe06603b663b1e06,0xe6066009905b665b,0x63e91e6066066009,0xe60e00e609901e69,0x65b665b0e606603,0x82c7676770660099,0xb03b80e08b98b908,0x3b5b3b5b2e02c03,0x8b960e6b0602e61e,0x2c2c6860601e68b9,0x604e63b63b62c070,0xe68b98b964bbb6b0,0x64bbbbb60660bb4,0x1e63b63b0e6bb07,0x368b98b960e1b606,0xe60909aa6a0602e6,0xe9707077663b63b0,0x606aa9a3a8b98b2,0xe9dd060696dd2e9,0xe1b0600e6773b93b,0xc4e68b98b91b1b60,0x607096a5c0600e65,0x960e90602e63b63b,0xe9690602e68b98b,0x670e63b63b0e6070,0x76762c9bba72e64b,0x38b78b97882c0e78,0xbb74b3b73b73b873,0xb5b3b5b72c2c872c,0x2c0b2c6b08fe6783,0xe61e6b1e66b60b6b,0x62c82c85b81e65be,0xb8da2e2b0e62621e,0x2b62b3b3b62622b2,0x2e626262b3e6a2ba,0xb3b6262aa8da2e6b,0x6fb3e61ea6fb3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := decS stop_W 32 [0x286148ca03286148,0x48d3d0386147aa03,0xd96146ca032bcd61,0x6146703d9614704a,0xa032dcd614803ccd,0x6146703268d6148a,0x603fcd2614703ecd,0xdd261470c3d2614,0x6148031dd2614703,0x78d2614670313d2,0x4a26147704a26147,0x6147088d261467a0,0x3dd03261472dd032,0x32614798d0326147,0x475dd03261474dd0,0xd03261476dd03261,0x2614798d3261467d,0x4704aa0d61467ca3,0x223d146aa0300d61,0x703223d14703]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 814 [0xe2b3b3b0693b2e6,0x602b3c61e060e060,0x608fe29663b62606,0xe25e6b54f80e6b1e,0x280e21e87e61e206,0x6b96b91e6b0e020,0x866001e6bbfb5e20,0x91e608fe22b82b0e,0x21b91b91b1b91b1b,0x3b61e2b7e61e293e,0x6fe29062264b696,0x4b94b4b94b4b91e6,0xe4b7e61e293e24b9,0xb1b0b90b93030661,0x1e63b63b67602021,0x23b223ba5b5ba6bb,0xb0ba0ba2b1e606fe,0x3e26b2b6b2b0baa2,0x61ea7e61e2cb22cb,0x1b1b0b90b902021e,0x6bb6a6bb02026266,0xabb0e63bbb63b63b,0xe36363b223b35b5b,0xb662b2b0b30b9360,0x3b6334b363b33b33,0x23b3b5b5b3b663b3,0x602b04b6326af3b2,0xb0ba0ba2b0bfe622,0x5e66b2b6b2b0baa2,0x22b2baade6cb66cb,0xec86bfb2fb0e280e,0xe667ffb5e2005e6b,0x1dfa6b5e28a8a885,0xb0e2a0021e6baa10,0x608fe23ea5e6fb2f,0x92b90b2b90b2b91e,0xe61e2cb22cb3e22b,0x94b4b0200e21e2b7,0x2e6202022920b90b,0x282e25b05b03b63b,0x20b90b96b6b0200e,0x63b0e64bfb202208,0xb20203e25b05b03b,0x20b90b91b91b91b1,0xb63b4e60202e230e,0x202e25b2b5b2e2b3,0xe2920b90b91e1b0,0xb0e2b3b63b2e6020,0xb91e1b0202e25b75,0xe6fb0202e2a20b90,0xe25b35b0ea3b63b0,0xb70b92b2b23b23b1,0x3b2e623b23b70e20,0x232e25b3b5b3b3b3,0xe20b30b96b6b30e,0xe64b323b23b23b3,0xfe25b3b5b3b3b33b,0x91b1b91b1b91e608,0xb7e61e235e21b91b,0xb6b32322030e21e2,0xb023a636630e2326,0x5fa6baa3e608fe2c,0xb223b3e21e6b1eac,0x202e21ea7e61e23,0x25c0e2a2625e1b66,0xa3b63b2e65c0200e,0x636363636220700e,0xb94b936363636363,0x94b4b94b4b996694,0x34bcb4b96694b94b,0x96996994b4b66cb3,0xb33fb363f1e4b696,0x600fb3394c4c1e3f,0xb6330e74b34b3322,56931135]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := decS stop_W 32 [0x2a8d147032a8d146,0xd1460328dd146703,0x47032add1460329d,0x5df0d1470328f0d1,0x14603d9591460328,0x260d5914703bdd59,0xdd1460328ec14703,0x146032ddd146032c,0x32edd14603d981d,0xd9fb1467328fb147,0xb1470325bfb14703,0x6032fdd146033a2f,0x259b2d460320ed14,0x2d46032ecb2d4603,0x3259a4d4605a25b,0x93d47ca0326b1d47,0x603251ed46fc0325,0x32ec2a46032592a4,0xa4803e3d2852a480,0x4b032852]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 694 [0x238e25e91e606fe2,0xe270e21e2b5e61e,0x73e230e26b779727,0x25e03e22b77a1e69,0x1e1b1e01e21e01e,0x25e01e2de032e25e,0xe01e91e01e21e01e,0x1e606fe2de032e25,0xea5e61e2a6e25e1b,0xe62621e1b0e62621,0x626db1e61ea6db71,0x62626b1bbc1b0e62,0xdb662261ea6dba1e,0x1e202203e21e03e2,0x20e0dbdb01e6b1e6,0xb006601e6022084e,0x2203e21e03e20dbd,0x1b1b01e1b1e61e20,0x601e60220a4e20e0,0x2e06b032320aa006,0xa0db81b1b032321b,0x632320e081e0a8bc,0xea6db7632321e1b6,0xb1e606fe26db1e61,0xe2b5e61e236e25e1,0x36e25e91e606fe21,0x1e03e21e2b5e61e2,0x1e91e61e202203e2,0xe6022094e20e0990,0x6fe202b2b006601,0x5e61e236e25e91e6,0xea0df66020661e2b,0xc90df66bc90df1e0,0x5e20db0060e0bc6,0xe6000e200e203e20,0x209db06b6b986b93,0xb006601e6022086e,0xf000b90b963e0dbd,0x90920f60b20b2920,0xdf61e0663e0a8b8b,0x80df0b90b91e0ea0,0x60bbc0b20b2626b5,0xe0a8b8ba1e0580df,0x2e25e1b1e606fe21,0x1ea5e61e23b0e23b,0x1e21e02e22e05e2,0xb6e04b4b94b4b91e,0x6fe300fe0cb0e0c,0xa2e38dbdb81ea1e7,0xe706fe31ea5e75e3,0xe3a2e38dbdb81ea1,0xa1e706fe31ea5e75,0x75e3a2e38dbdb81e,0x871e3a03fe31ea5e,0xa3e31e81b1baa1e7,0xb3e21ea5e76e306f,0xe63e2320b1b0b2e1,0xe93e3228ba8b0ea5,0xb30b1e32b0b90b0,0xfe38b2b8b0e2b3e7,0x3a2e31e81ea1e708,0x1e706fe31ea5e75e,0x5e75e3a2e31e81ea,0xe81ea1e706fe31ea,0x731ea5e75e3a2e31,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := decS stop_W 20 [0x52a46032f3d52a47,0xa4705a252a4603d9,0xc4d63d646fc03252,0x12d4601c4a264603,0x4705c32594605c32,0x46dd9546705c3259,0xd954605c3d954603,0xd701c3a0d54601c3,0x3252a4c7703261b8,0x1c8d70326184d670,0x703259156d770326,0x32610a70219610a6,112]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 121) (nx := stop_x_6) (decHints stop_P 575 [0x2b0b6b0b2b773737,0xb2b72b72b0b70b77,0xb2b72b773372b8b8,0x76b76b72b2e76b72,0xb6b776b76b76b72b,0xe86b2b2b82b6b6b2,0xb872b786b76b72b1,0x2b8776b2e2b76b76,0xe81ea1e706fe32b8,0xe31ea5e75e3a2e31,0xb1e3a0b6b0b0e83,0x338ba8b0ea3e70b3,0xb2e21e01e21e05e2,0xfe03e1b4e026e01,0xb86b8ba6ba8b8ea0,0xea0b4ea86b86b86,0xa6b7ea8aea82ea0b,0x1e88b0ea680dfa8b,0x88ea5e01e81ea5e0,0x1e81eade01eade0,0x87e01eade088ea5e,0xb001e80e08001e,0xb9e9802e808a8a3e,0x5f2b7e986b86b1e2,0x2b85e01e2b0dfe96,0x82e085e08002e82b,0xb81e082b82e2b5e0,0xb86b86e6b5e02b82,0xe6b886b886b86b86,0x886b886b6b854f83,0x6b86b886b86b886b,0x6bdc6bdc86b86b88,0x8dc2e86b6bdcdc88,0x6b86b86b86b9eadc,0xf87ea87eac5f4ea8,0x1e01e81ea6bbeac8,0x326b6b02cb020202,0x337c7c223a6630e2,0xe3fc7c7c8383388,0x397f634b39383388,0xe034b34b1e034b4b,0xb94b4b91e0694b61,0x832320e30bfe04b4,0xb6b030030300e33d,0x4b330e6361e36b36,0x26b6b331e0232822,0x74b20333e03296f8,0xb7bb6bb4b7e7f678,0xfbb4b64b4b65e07b,0x1fe04b0bbbb4b20,0x3823236e04b2e04b,0x4ba3f201df0e0200,0xb34b2362f3200833,0x204b3383e04]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((((((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8) ++ stop_d_7_9) ++ stop_d_7_10) ++ stop_d_7_11) ++ stop_d_7_12) ++ stop_d_7_13) ++ stop_d_7_14) ++ stop_d_7_15) ++ stop_d_7_16)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15) stop_l_7_16)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 532 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := decS stop_W 32 [0x143ed70326142ed7,0xd8032614b4d70326,0x5144ed77032614b4,0xa8032514dcfa8032,0x2614fa77032511af,0x4fa77032614fa803,0x3281d14fa7032591,0x4fa7033a8514fa80,0x703d9514fa703851,0x2514fa8035b514fa,0xb70325145ed7035a,0x5104d8b7032547b8,0x8b832514c48b7032,0x5c7d48b7032514c4,0x8b703259148b7032,0x3285148b8032ec14,0x148b705a25148b70,0x325b2d48b74b325,0x1d8b703252a48b7,0x70325146ed703251,845235821]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1686 [0xdf1b220b20b0b4e2,0x6223b23b3b4e24c0,0xb25b5b22cb25f2df,0x1fe26cf22cbcb225,0x3e27e4b1e65e24b0,0x261e4b7e64b2e24b,0x91b9264b9f92df4b,0x2b4b90e01b90b90b,0x1e6cb4b5b95b0cb0,0x4b64b66002e6964b,0xb99009691b606fb0,0x6094b04b4b94b4,0x3e099099064b1e06,0x20b20b0b4e204b4b,0xe27d0e24c0df1b2,0x3f227da22623b23b,0x3e27e1b1e606fe2e,0x33df221ea7e61e23,0x301df6b22ac6b229,0xffb27d8260027d22,0x30e230e24b32703d,0xe2326b331b6b6b32,0x2833a6330e633f32,0x30b30b0b339b1e32,0xcb3cbcb33239b9b3,0x32b33733a13df233,0xe91e706fe3d90df3,0x1e2b5e75e32b2e35,0xc0b0b30b2e31bdc3,0xb8b3738330e0b33d,0x73001e30036b388,0x306db0fb2b2bdc70,0xdc3fbdbdbfbdc773,0x326b383792dfdb37,0x83fb3737cf2333d3,0xe3fb3db003e3663,0xe0362b336337db77,0xb231b90b30b91b30,0x2b64b3a03df4b2b2,0x2b2b32b2b74d2df2,0x63631e62b2b5b35b,0x6063036363006363,0x2b92b2b99009692b,0x2b60bb06092b02b,0x2b009909906bb1e,0xb3831e02b2b03c0e,0x233b03df6d2df326,0x66383fb3735d2df,0xe03033fb343f3b0,0x60042f7fb3394c4c,0x7fb77bb3bb33c1f3,0x62b33fb3c3002b37,0xe01b0e380e30e03,0x33a0e36d0e37333b,0x3302e3003003e36,0x4c6b4c6b70071e3,0x1e3c1f330030dbdb,0xe508e5007070330,0xe5755cb05590e59,0x3003e30e52b0e52b,0x970071e31e52e300,0x51e32b330031e51e,0x10771e07e507071e,0x2b0e010100113b0e,0xb2e052f709779007,0x5115072b72b1e102,0x171e11e51e17e505,0x1517171010101017,0x2b2e01e51e95e05,0x511e50e11e01e51e,0xf01e590e590e501,0xe5151913df21e51,0x600605fe12b0e52b,0x2b61e11e51e91e1,0x3e52e152e11e5906,0x31e11e5cb0e17e50,0x5131310131310131,0x31e51e91e7300351,0x1e71e530302b3030,0x5fb58532e50e10e5,0xdffb575a3557d35,0x10155a0e5fb0e51b,0xfb34c4cdc9dc9330,0x717173fb03030c1f,0xb2e15b10e5112e57,0x1e59b50b50b59b55,0x1813df255cb5cbcb,0xfe12b55b55b0e515,0x11e51e91e1699605,0x52e11e599692b61e,0xe3072df8331e51e1,0xe3c62df2e3e80df5,0x401df33a3370e370,0x3fe31e81ea1e75e3,0xdf8551ea5e75e3a0,0xb8db0e5a00fe5d92,0xea1e59ea1e59ea8d,0xdf42e35e51ea1e57,0xee341e3400fe30a2,0x35e41e35e41e31e4,0x2df40e31e41e342e,0x3344335c0df4331a,0x543437003cc330e0,0x43441e341e3450e3,0x433455474741e31e,0x553551e41e72e32e,0x31e52c0df31e50b8,0xe5a5570e570e58cf,0xe474741e31e5de30,0x471e51e3a2e31e51,0x5123df81e537e574,0x5501df35590f1b1e,0xde30e5a5570e500e,0x31e51ea1e71e31e5,0x37e51e71e51e3a2e,0xcf1b1e5223df81e5,0x5570e560e5cb3558,0x1e71e31e5de30e5a,0x1e51e3a2e31e51ea,0x9558ddc5576e51e7,0xc5613df650e3b559,0x3455a573b3b59cfb,0x57a373784bc47734,0xe535571e57a44a5,0x5cba557ce5323df8,0xea1e71e31e5de30e,0xe71e51e3a2e31e51,0xcb0e5400fe537e51,0x31e55e41e31e5de3,0x37e51e41e51e342e,0x50b50b0b1e59b855,0x570e570e5223df35,0x1e5de30e5323dfa5,0xa2e31e51ea1e71e3,0x82e35e51e71e51e3,0x30b30b0b1e3723df,0x370e370e3923df0e,0x706fe3433e23dfa3,0x5e3a2e348482e474,0x5cb3554a4a2e7447,0xe31e5de30e5a00fe,0xe3a2e31e51ea1e71,0xe5353b6e51e71e51,0x59b50b50b59b53b0,0xb53b0e525cb5cb0e,0x47472e40e5a55753,0x47474741e51e4747,0x57744a2e71e51e47,0xb20b3e25e574471e,0x6223b23b3b4e2420,0xa0f22acf4222f2df,0xf2e243e2be406fe2,0x1e41e61e464d1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 32 [0x495d703259147ed7,0x70325148ed703261,0x994980325101da5d,0x2614994980325179,0x4980326148949803,0x1439497032512939,0x49803261c9497026,0x7b79497032512979,0x7032851794980325,0x17949803d9517949,0x7732517949770325,0x7949703a0d517949,0x325161d49703252a,0x9497032519ed4970,0x3261429498326142,0x98032592d1294980,0x12949703259b1294,0x803d951294970326,0x29497034a2512949,0x3251c2d49773251,0x10949703251e9497,0x325150d4970326]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1649 [0x551b0e51b0e50055,0x413df61e53c01e50,0x3e20e5a0e5a0e5,0x60061e21e52e2002,0xe5a3e20021e51e1b,0xe20e05e50606522,0xe211f67e2420b20b,0xef2df4225b25b5b1,0x2202e2006e23c22,0x204404e40041e2,0x43e0440640221e02,0x59b5155b55b51504,0xcb5cb0e59b50b50b,0x5155b55b51595525,0xe71e59e41e5de40e,0xdf87e51e41e53e41,0xa4db840e5ade5d92,0xa4a4a4a41e5a446e,0x1e5aa443ea1e51e4,0x1601df2e15e5a44a,0x84030404037112b1,0xb1184481fb233248,0x1ebfbfb001166ebe,0x63b3b03b3b02020e,0xb001e6966b6002b0,0xa662b2b662b060e3,0xb040e060e02062cf,0xe60e04080e060206,0x5e0606b6b0060fb0,0x21b26b200bc1df02,0xb022e024b0e2d1f2,0xe020bfa224b4b22b,0x20406b0220016f20,0xe253f22008042e0,0xe021e00e6b200208,0xe4fd1df7c4414183,0x182002440db407c2,0x82e46b6b05500e41,0xe40b0e492f46b1e4,0xb1e40b0b447b47b0,0x7b7b440b40b0b447,0xf1b1e41b0e44b0e4,0xe40c44bcf2b1e451,0x2f7e46bee46b4408,0xe6b1e46b5e46b449,0xdf8ce275f09fe29,0x464641e200e202e9,0x3e26b46b46b446b4,0x148483e644661e28,0x3311411e12df313,0x33f5f43303535530,0x5303e12002780df4,0x31e1233243430035,0x4337e43411843343,0xb30e40e347b47b6e,0x434831e434340e36,0x343443737ae4330e,0x7eb71c1e43eb36b4,0x7112b117711c11e4,0x8400114343661c1c,0x4481eb1c1c323284,0xe14ae140e1eb1e18,0x12244223e4022df2,0x41e1244200e4044e,0x82eb24424421e15e,0x14141f3f311e45e1,0x1022df0e170e1313,0xe3003112233414,0x44332e4000e30030,0x80df332383232323,0x1143433832e45e18,0x12233224e302fe13,0xe41e123321e3034e,0x3323323421e11e31,0x14114113e35e1332,0x2244223e472e149e,0x3e1244200e4044e1,0x72724424421e15e4,0x7b47b6e4339e45e1,0x34340e3830e40e34,0x7ae4330e434831e4,0xe43eb38434344373,0xafe11e47eb71c1,0x41e17e04e13e01e4,0x5e15e0401e11e01e,0x3f11401fe14113e0,0x4047e12244221e4f,0x1e15e41e1244200e,0xe45e182eb2442442,0xe0c32df522df221,0x40231f6e20206e2,0x6e24042e020204,0xe020024e40046e2,0x200d32df02044064,0xa22df022e01e2424,0x2b22df4228c422,0x4042e0202040402,0x42421e01e242420,0x21e04404431f020e,0x1242df7c10445e02,0xdb04db50e14140e,0x25544221e144224,0xf31441e51e41e120,0x41e30e13141442d,0x2441e14322535053,0x53500334341e1200,0x242542df0c4f0340,0x80df4274f2e01e24,0xe027e031f0a7f42f,0xf441e0246b20e086,0x110bfe092f44f80d,0x1e17e05ee1842df0,0x1e41e11e00e182e0,0x1e51e074f01e11e5,0xe1942dfdd11e55e1,0xb040402250e14140,0x4f0e41184db4484d,0x202020e4780df448,0x10113e53e142a7f4,0x182e01e17e0502fe,0xe11e51e41e11e00e,0xe55e13e51e031f01,0xb300fe50b50b5583,0x483737320e32343d,0x46b33410e5158db3,0x6b37371e51e46b47,0x15e574481e583438,0xb6f0e1242df0e101,0xf2e102e100e100e1,0x2df0e1b9f0e1842d,0xe13e04ebdb451194,0x11e04e18db448eb1,0xc4f01e11e51e41e,0xdf1e21e55e11e51e,0xe23d08fe200e2090,0x1e202e202880df4c,0x53f2e242262e2be4,0xb48db2e41e61e464,0x84484486e01e48d,0x10e01be04db8408,0x6fe086e01e45e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 32 [0x61449703261f9497,0x9703286144980219,0xa261449703d96144,0x4498703261449804,0x7326144977a03261,0x1449703a0d614497,0x7732591449703259,0xd514498032fb1449,0x703252a449703260,0x325449705c325449,0xd70325101d49701c,0x2514bed7032514ae,0xd2d7032514ced703,0x51429d2d83251429,0xd70328514d2d8032,0x2614ded7732514d2,0x1b7032614991b803,0x2614891b83261489,0x91b703214891b703,0x32614291b8026143,0x32da141b70]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1823 [0x204e22e05e2cb020,0xe01e20e046e027e0,0x48b47b40efe03e41,0xe640e640e647b48b,0xd2df90e649e2df80,0xf0e63b03b3b6064c,0x664662e40c66ed2d,0x4060660060046464,0x446b6b46b6b4646,0x60e00e6046b0640,0xe08800e406606606,0x3b003c02e6966b64,0xfa662b2b662b060e,0xc66002606606be2d,0x606b6b046b0e0601,0xe243e25e08043e02,0x2d2f41e23b67e240,0x21f2df220f2df41e,0xe41e274f3e2401fe,0x1e61e4641e243e2b,0xf69e240e243e21e4,0x4220f2df61e2803d,0x2401fe2cf2df225b,0xe4b4f5e41e2a7f3e,0x1e61e4641e206e25,0x3c03e242420e01e4,0x4220c4221f2df620,0x1f0220240e2cf2df,0x1ffb7e2007e40e03,0xb2005e40602e6468,0xc2df0e24b0e21b26,0xb4b22bb6205d0229,0xb1e2fb2df2dfa224,0x80e2e3ffb1e24b4,0x46b6b94ffb3e2022,0x2e60e0202006b46b,0x9c09fe20040e8060,0x1e231f22401fe2cb,0x82f2e233e24338e4,0xe0433463361e464,0x211f67e240e240e2,0x3df41e26c0df41e,0x43e2008e23c228,0xe46400441e202022,0x40221e0200204403,0xe50550443e04406,0x500e520e51b0e56b,0xe5313df61e53c01e,0x20e04e20e5a0e580,0x61e2522e583e200,0x83e20021e51e6b60,0x3fe527e5060622e5,0x61e2525301fe29c0,0x52536e21e51e6b1e,0xb50b0b1e507e51e6,0x50b0e5f90df1b550,0xf61e591f01e5250b,0xe5a58b58b0e5c13d,0x2522e583e2008e20,0x6b86b6b660066002,0x61e583e20021e50e,0xb590b0b506e5060,0x951517bc59b5100b,0x588b8b5905500559,0x5586beb03131005,0x5506b1e06b001015,0x1e455081551bc448,0xb3447b40b40b47b,0xc1e4d3f71e4a40b3,0x447b47b0e4d23df1,0x480e3434343440e3,0x5f1e30e434344343,0x343443737ae4334f,0x7eb71c1e43eb36b4,0x88e00b00b3e01e4,0x4a47b47b4a4633df,0x8e0807b80b40b87b,0x80e088488480e484,0x84802fe082e085e0,0xe4a40b40b3e45e04,0x33df1c1e4833dfa1,0xb40b2e48b48b0e47,0xf04fe482e4ec1e40,0x8e4b4f46b41e6b84,0xb1c6b1c7e486b86b,0xe5a01fe5855be46,0xb373720e3233db34,0x833410e51503430d,0x8837371e51e48474,0x516e574481e58343,0xb50b59b5150b50b,0x1e525cb5cb0e59b5,0x55b0e59553b53b3b,0x72e3db31b0e5a55b,0x31b32e53db3db373,0x581b81b1b771b1b3,0xe5831b381b37371e,0x9b2e19b15e578781,0xb0e59b50b50b59b5,0xb55b0e515125cb5c,0x1e1699605fe12b55,0x99692b61e11e51e9,0xb512e51e152e11e5,0x50b50b59b5159b59,0x595525cb5cb0e59b,0x5de40e5455b55b0e,0xe53e41e71e59e41e,0x1353153435e51e41,0x4545454535354545,0x40ffe30b30b330e5,0x58351e41e342e35e,0x1525050115155311,0x340b0b31e5454571,0x348b8b3737330b0b,0x5533445542e53345,0x1151571455475573,0x93b3b577563b3b50,0x5ebeb343455a52b5,0xbc0b6bdc50b40b47,0x7bc8b8b8557c6b0b,0xb51ee512e51571e5,0x51e34ce3cb10b550,0xb550b0e55e41e353,0x51e43e51e342e350,0x7b20b20b27b6e25e,0x6e25d221e06220e0,0x60061e202202e200,0x2091b01b1b91b1b9,0x660660221e022020,0x3b3b020202b2b3e0,0x961b2e64b063b3b0,0x60e02b060e3b1e0,0x60e0201b01b0602,0x1b1b060e04b0a2e,0xc1df4b225e060e06,0xb22e020020e05e2d,0xe024b21b01b02204,0x66e2006e24b04b2,0x660e020023e1b60,0x21b2e2ec1df02066,0x20024f20e026e01b,0xb04b2e0201b01b02,0x21b1b202201e2004,0x4b028e01b1b01b1b,0xccf0dbf004b4b4e0,0x21b4b262f0e2d1f2,0xa02fe04b5e04b1b,0xa24b21e01b26b20e,0x4b1b701df4b1b5e0,0x1b0b1b0a00fe0b7f,0xb0b01b7b1b7b7b1b,0xb1b40e1b6b1b41b0,0xb1b0b1b0b0b1b1b7,0xba4ba4bae1b7b7b1,0x4ba4e1b02e1ba1b4,0x8fe1b1e6b9e1b4ba,0x2b42df021e1bb7f0,0x6b020026e0426b2e,0xe0a04b2e020201b0,0xe23e020e06b6b021,0x1e2025e0cb0201b8,0x9e03e1bbe01e25e0,60938]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 32 [0x6141b802196141b7,0x80eed26141b70328,0x26141b870326141b,0xd77a326141b77a03,0x14cb11d7032614fe,0xd7021961411d7325,0x1411d703d1d51411,0x8036146a9973b325,0x3999703851470d99,0x32614c999802614,0x9998032547b79998,0x52a4799980385147,0x9870325179998032,0x409998032514c2d9,0x385141a99803261,0xd49987032511a998,0x51d8d4998032510f,0x80325101d4998032,0x61499703859b1499,0x9977032614998038,0x281d149970325914,0x32fb1499703]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1821 [0xe07b68b68b67b6e6,0x661e03b03b3b1e60,0xd2df0e63b03b3b60,0x60660600ae6bb66d,0x1b066001b63e1b1e,0x6606060e00e601b,0x62e0aa06a6060660,0xb3b05d0600961b2e,0xb006600260061e03,0x61e02601b1b01b1,0xe21b8e25e0a04b2e,0xdf020cb029e01b0,0x1b3e01e29e05e27c,0xe023e02ce0341df0,0x92df0e2933df0e2e,0x20e0600200426b2c,0x6cffb1e24b31e2fb,0x1b6b6b0e020280e2,0xb3e20220e06b1b6b,0x4ba4ba0602e6c7ff,0x60020e01b21b4e2,0x2202007e1b5e20e,0x3e4b0604e60e04b,0xb4b227c0df4bee20,0x3e27e1b1e606fe2c,0x4e21e4b7e64b224b,0x4e27b20b20b27b20,0x5b1e2623b23b0e20,0xfe24b2200225b25b,0xb6b4b4b1e67e2801,0x3e26b4b6b4b6b4b4,0x904b84b87e63e28,0x906fe092e05e93cf,0x1e95e01e2b5e01e,0x960e989695e02b2e,0x3b9697b98b98b97b,0x9ad99ed0e92e03b0,0x908809002e91ea1e,0xe0a99099099009e,0x9000e90aa0990a09,0x5cb0ae58552e0909,0xe2b2e9002e90e505,0x9091e56e90091e51,0x599001e590902b90,0x2e9cb0e5055904fe,0x91e51e2b9009900,0xb91e01e52e900990,0x95e509091e590902,0xaf060026190df600,0x90026090902b9b,0x1e60e3b2b0902b92,0x60966006e3b6969,0xb66bb66b3f6962b6,0x9691b60666f02b62,0x3b092b02b2b92b2b,0x10102b2b006bb00e,0x3b192e19b2e15150,0x1512b12b1019193b,0xb91192b92b90e10,0xf2b490b2b7b97b2b,0xb90b97b942b2b9dc,0x1b4b94b2b1b97b90,0xb4e2b0e1b2b2b91b,0x91b1b0e93b93b2b1,0xbbb1b92b2b91e2b9,0xf6b4c6b91b1b91bb,0x92b91b2b9bb1b947,0x20f1b92b92b92b0e,0x2b9bb1bbb1b2b91b,0xb6906022651f1e1b,0x6241b1b423320202,0x1f1b3e6a44a6bb26,0xb660e3b1e62b9666,0x4f1e606fb0a1fa62,0xe6bb6670e61b1b6d,0x7b337449442b3370,0x2b733743347b2b2b,0x1f2b0e72b7b7b2b7,0xb0e7eb7eb72b8e77,0x5050e72b72beb72,0xbeb92b2b115b1177,0x3b3bbb992b2b02f2,0x2b05501102b2b0bb,0x2b2bebeb2b12b12b,0x337442b44eb33711,0x33761f8b8beb4334,0x92b2e7a7b7ba7eb7,0x72b0e7eb7eb7a6e7,0x30404030e7eb7aeb,0x4eb7eb73374eb840,0x770112e731e184,0x1eb2e7fbfbeb0077,0x51172b77eb1c0e71,0x45351310e51719b5,0xb57570b0b540b0b5,0x3b3b610011e588b8,0x1551a72b773b3b76,0x2265755761f55db7,0xb426620202b69060,0x266a72df6bb241b1,0x6961b2e6a44a6bb2,0xb0cda62b660e3b1e,0xe61b1b638f1e606f,0xe6bb66bb6a6b3f1,0xb2e15b2e15150101,0x1012b1bb3b3b1912,0xdb112b112b01512b,0x841e10100e12b2b1,0x1844db1db23324db,0xbdbdb100e1715c4e,0xe1db11dbdb660ef,0xe5112b2bdb1c1db,0x19b551310e570e53,0x7570b0b590b0b517,0xb0e7971e52b8b8b5,0x3b763b3b61001552,0x72b155172b72b73b,0x310e570e531e5755,0x753595951715b551,0xb2e791e52b52b575,0xb763b3b679795572,0x572b1551011073b3,0xb551310e54535575,0x4575753545851715,0xb67db79557a1e5a5,0x51011073b3b763b3,0x1050577575571c15,0x3b9110e9190e19b1,0xb05501e2b099093b,0xe3b6e02b1e01192,0xb92b2b90e3b1e0cb,0x2b91e01e2b1e01eb,0x2b2b92b2b91e02b9,0xb5e00e3b0e0bb3e0,0x40e030e021e00e3,0x21e04080e0fb0208,0xf3b03b2b303b03b2,0xc0e0600fbfbd4f38,0x66f0fb9fb90fb4c4,0xbbb6bbf4ffb660e0,0x3b03b2bfb4e0bbf,0xe5602ba2ba1c03b,0xe500e500e500e50,0xe500e505500e50,0xe576765e076760e5,0x5a1b4c1b1e067761,0x556f767f4f61e01e,0xe505e502e51e01e,0xe500e500e500e50,0x60e500e500e50550,0x7761e576765e0767,0x2b61e01e51e91e06,0xe502e51e01e59767,0x50b50b0e500e505,0xe5055050b50b0e5,0x696eb60e5058b58b,0x8e02e5a6eb61e01e,0xe01e5a61f971fdc9,0xe01e571fa6a61f61,777006673]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 32 [0x149970321fd14997,0x3d951499703d1d5,0x514997035b514997,0x34a25149980360d,0xa4997035a2514998,0x80325142fd703252,0x9148a7038514a98a,0xa8032ec148a70325,0xd95148a773285148,0x8a803e8d5148a703,0xa25148a80325b514,0x8a704a25148a7033,0x325143fd705a2514,0x4d70325433d14d70,0xa25476d705c32541,0x70e2d325433d7034,0x514f8d8032514f8d,0xd803251486d77032,0x51409d870325144f,0xd803251409d70328,0x991d703260d5145f,230682]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1932 [0xb50b0e500e500e5,0x5055050b50b0e505,0x96960e5058b58b0e,0x1e52b62b61e01e6,0x692b61e01e51e95e,0x4e502e51e01e599,0x4e53b0e5cb03bae5,0xe2b1e91e01e90e50,0x2e01e55e91e01e51,0xe53b51e01e51e02b,0x2e10150e11e53b01,0xe500e500e500e5,0xe513b0e1cb13b0e1,0xe11e005fe100e500,0x1e02b01e11e51e91,0x1e53b2e13b2e11e5,0xb13b116e51550551,0x17171e11e53b0e5c,0x515171710101010,0x2b2e01e52e97791e,0x1553b579791e51e0,0xb50b3e503e53b0e,0x53b50b5cb0b3b5e5,0xb1e91e01e90e502e,0x1e51e95e01e51e2,0x3b51e91e51e02b2e,0x45851e11e53b01e5,0xa1e5041e51525a5,0xa971fadc97e1a545,0x2cfa63b63b66baa9,0x34e52e153b13b1a6,0x5151a5a535458545,0xa0e540e50a51510a,0xa4ca9dc977010155,0x9aa3ba3b63bf4fa6,0x5111e5755aa3b93b,0x1f2b4eb373742b0e,0x2b71fdc0b2b0bdc7,0x8d02f2baa0b70b7a,0xe7a2b7b2b7b2ba2b,0xeb72b7a6e7dc72b0,0xba2b772ba77a7eb7,0xa1e7dcebeb4ca2b2,0x2b7a7a71f72b761f,0xad3f1e702f2b72b7,0x9b510e535152ba2b,0xb5cb0e59b50b50b5,0x9553b53b3b1e525c,0x3db0e5055b55b0e5,0x8db373780e3833db,0x778833832e583db3,0x83838837371e52e8,0x7171175e578781e5,0xeb03b3b092b2b917,0xe52b0e02b005d0,0xe02b0eb040e0552b,0xe520e530e5002b1,0xe520e530e51b0e58,0xebdb0e5055a0e500,0xe52ea00a00aaebdb,0xa00a1e52ea002ea1,0x1e5a6e50a0a1e54e,0xe51b0e580e520e53,0x55a0e560e520e530,0x59eaebdbebdb0e5a,0xea1e57ea1e59ea1e,0x5c90df15515a6e51,0xe01155105110505,0x501c40501c1ceb04,0x1552b5501e50041e,0xe540e580e510e585,0x55951510e520e500,0x2b400eb002e40e50,0xb42b4800482e51e4,0x8bb0bb02b1e51e42,0x6e52b442b1e58040,0xe580e510e5851554,0x1510e520e590e540,0xa4a4a2e40e5a5595,0x2b4a4a41e51e42b4,0xa2baa2b1e51e42b4,0xe52b442b1e5aa44a,0x505952b51531546,0x50115111e5775115,0x8b7b8b7b2b2e0550,0x2b5b5b2b5502b1e0,0x911eb0e3eb1505e5,0x150112e09eb580df,0x2b0011eb53533eb1,0xb7b8b7b00eb1c4e0,0xb050501c2e0aeb08,0x550a5b5beb5baae,0x542e512e515002b0,0x5b515cb15b3e522e,0x1e4a4a4a4a2e40e5,0xa4a44a4a4a4a41e5,0x44a1e5a442ea1e54,0x30e55b41e55b2e5a,0x5cba5b55a9e583e5,0xaebdbebdb0e55b0e,0xe57ea1e59ea1e59e,0x5ba1e55b2e51ea1,0xe09b30b30b39b30e,0xf03df030cb0cbcb1,0xb02b35b35b353030,0xe35e01e35b010105,0x4fe02b6e01e99e01,0xfe09b48b48b49b40,0x7b0447b47b0e401,0xbe01e45e03e47b2e,0xb00b08fe048e03e4,0xb4a47b47b4a47e00,0x2e07b07b80b40b87,0x84884a0e4a47e07b,0x4a02fe082e088e08,0xb03fe40bce45e04a,0x41b41ea7e47b0e47,0x41ea2e418f4a492e,0xb1e41ea1e41b2e49,0x80e4a1e47b4a0e47,0xb48b89b2e45e0844,0xbe0a0e4a4be08b89,0x4aa0afe076f83e08,0xb2e07b2e07b4aa7b,0xb99b95b907075b97,0x7cbcb97299b90b90,0x7570e9c03df299cb,0x919195b92b95b95b,0x7872b72b6e79795b,0x79776e9779977978,0x799797997972b997,0x711e2ba797992b79,0xe0724884111c0e0,0x10511578d03df21c,0xa7a1173b175b4901,0xdc7791e71c771c77,0xfb7891e7a0e71c77,0x1782b77aa1e790e7,0x40b49b4115b15b0e,0x124cb4cb4249b40b,0x545b4115b15b1e14,0x1e11e404fe15b454,0x62e40cf4641e15e4,0x12e011e45e141969,0x5015510112e01e41,0xe5044005b505115,0x5cc5004455450050,0x5400e50550500505,0x699778d2b1e75545,0x42b75c2df670e3b7,0x73b553b2b773b3b5,0x72b37371e2b77373,0x1e372b1e71e2b72b,0xb9b330b30b0b339b,0xf233cb3cbcb33239,0x33733b33b3536c2d,0x6fe33b353533b3a,0xa2e382beb2e2b1e7,0xb0992ba2ba5e75e3,0xb39bc90b0b900b0,0x8b8b2b0b0b90e0bc,0x1e9bc1919905502b,0x20e91912b2b0e9bc,0x14412b441e92b929,0xefe10ae19db2b9,0xe19e02b6e01e95e,480]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 32 [0x91d70328517991d8,0x2861491d80325179,0xb0d803261491d703,0x512bb0d7032514cb,0xd80219614b0d7032,0x1419d83b032514b0,0x703251419d703285,0x5147fd70326146fd,0x8033a251424d8032,0x42bcb8703251424d,0x32514e1dcb803251,0xcb702195141acb80,0x9c2514cb80219614,0xcc903219514cc803,0x2514cc7703219514,0x8fd77032514cc803,0x32614a6d7032614,0x14afd70326149fd7,0xa7032146aea70326,0x61439ea70321489e,0x9ea703214c9ea702,206364]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1995 [0xb1c1712b113712b1,0x1e100474007662,0xb10e2b72722b42b4,0xe140e12b1e12b442,0x3e40e130e15b15bd,0x200e4046e1224422,0x24421e15e41e1244,0xb6001e45e1727244,0x60e3b003c02e6962,0x2df2b662b2b662b0,0xe060e0663b003bae,0xb042b0e02b62b062,0x8e02b043e02602b2,0x7e27b20b20b27b2,0xb1e211f6223b03b2,0xb07f2df4225b25b5,0x20209e23b0229c23,0x41e200220042e262,0x1e0200204404e400,0x10443e044064022,0x900712c185f2c2c1,0xb09009a00a92c80e,0xc2c67f37f2c002b2,0x4112c71cf72c1002,0x14414114277242c8,0xaa992c2caa99aa99,0x99402fe1152df911,0x971e141267726947,0x19492e41e1647497,0x5e1767697442b61e,0x48b47b466442b42b,0x63b664663b47b48b,0x45b63b43b65b486,0x4662e406640e2df6,0x46466466492e6466,0x6446b946b9464646,0x90e4de66b46b4644,0xa9db80e91e62c92c,0xdb002b2b09009a00,0x15155710100db0e5,0x171db1aa99aa00db,0x22c2c84db486fdb7,0x94141aa141499727,0x763b3b6011017719,0x53b1e2b93b3b50b7,0x7994949bc74743b5,0xbc0e72b441e92b79,0x49b4149b49b41479,0xcb4cb4249b40b40b,0xb0e4943b43b45424,0x40b40b43b0e45b45,0x76b3e41e714fe43b,0x6e21e479791e47bc,0x220e07b20b20b27b,0x4b23b2e0623b03b0,0x2202e2008e23b022,0xb1b03e1b60061e20,0x600222e062002201,0x373b70a2b3e06606,0xb70b70b79b73b737,0x5b75727cb7cb7279,0xb757573b791e75b7,0x92b92b92b90afe73,0x1e2b00fe72b2e72b,0x92b2b9112b0e32b1,0xb5b32b112b0112e0,0x3e0100100112b332,0xabc02b92b9002b2b,0xe2ba2bbc4e02b2e0,0x1e04bc8413313e02,0x52b11a1551005115,0xc008800112b55a5b,0xabc00889bc90e0b,0x2bbc2ba2babcaae,0x941331252df9ddbc,0xe914419114633649,0x9ecf0e9c9f0e92c0,0x92ba09dd02b1e900,0x2b0e92b9928f2b0e,0x9417714a2df95c2b,0xe914414114277249,0x801df0e9002e92c0,0xb2b0e92b095c02b9,0x87292df75c11aa12,0x5c67767b8b8b7b11,0xe00ea1e2b5b115ba,0x85caad9fa8a00aa0,0xb2ba2b5c2b0ea8a8,0x7b060e05a2df0e02,0xbb03b07b08b08b0,0xb03b05b0ad003b0e,0xbbbba98890e05b03,0x5e028f92c87f2c9a,0xc9f99c9f99a9bb9,0x1f2e01af01fe0ecf,0x2c0e32c14e093e0b,0x9114633642c8411,0x440e12c030532c11,0xa2cd9fa81e9aa991,0xa064f2ca892c92c8,0x92c2c87f2c802c0,0x2c2b002c992c2c09,0xaa0882c2c002c02b,0xb3b67b8b8b7b1001,0x3b75b3b3b5b57763,0x1103b5b5b2c5b3b,0xc2c48f2c872c70e8,0x872c782c882c2c82,0xc82c8771e2c73f2c,0x7f34f971572c2c72,0x712c2c877880f85,0xf0b2c0b89b2c1807,0x8cb7cb722c9b2b0d,0x75b2c3b73b75b2c2,0x2c3b2c5b2c5b73b,0xf778780812c183f,0xc785f81e780f0e78,0x80f8778787885f72,0xdf837f82c2c8877,0x5f72c785f81e782b,0xf737f72c72c78788,0x88410012c82c8737,0x1101551711420024,0xe737f7785f779780,0xf0e785f8772b0df1,0x2c7781e780f1e73a,0xb60b30b67b366378,0x5b35b6cb30e20e67,0x3232064b36603cb6,0x3232323232262262,0xb94b4b91e6266232,0xe362624b94b94b4,0xfc6f001e4b8e6262,0x7b00b00b07b0c6,0xcb0e03b03b0e04b,0x232320e0cb05b05b,0x32321e024b2205f,0x3e4b1e024b4b21e,0x20b20b27b1e20bfe,0x25b25b2cb262e27b,0xe200e2ff2df202cb,0x4641e243e2be408f,0x90df2001e41e61e,0x2007b00b00b07b0,0x5b0cb0e03b03b0e,0xe21e05e20e0cb05b,0xfe03e41e01e21e01,0x62663b23b3b6620b,0x2663b23b66262626,0x22e6262623b6263b,0x64b3e64b660e22e6,0x266266266262621e,0xb4b4b1b2e62624b6,0xb664b1b4b1b4b4b1,0xb21e4b6bb6e644f4,0x8f4b20e4b2e2f0e4,0x262624b4b24b4b2d,0xa1df4b4b204b24b0,0x4ba8f4b4b20e4b29,0xe4bbb4b664e4b24b,0x4b262624b24b1e23,0x4b6c293f24b4b24b,0xbb64b4b6bb9e4b66,0xb47b40b43e4b6bb6,0x40b40b47b1e40b47,0x2b0e41b0e44b447b,0xce1df0e41f1df0e4,0x1b00fe4bb444b8e4,0xb1b1e4bb5e44b7e4,0xb1b4b6b1b4b0e1b6,0xdf0e21bbb1bbb4b4,0x422600fe24de2352,0xce41e24ae2f1f2e2,0x2df0e21e41e61e46,0xb00fe2702dfee245,0xb4464645e2901df4,0x4b3e21b41b41b441,0x44b44b3e644661e2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 32 [0x9ea703261429ea8,0x70322c14ea703261,0xd614ea8032da14ea,0x80219614ea703205,0x14ea840d032614ea,0x3280d14ea770326,0x14cfd7032614bfd7,0x70326da443d70326,0x14b6d70325914d4d,0xa702614396a70326,0x614296a803614a96,0x6a703214096a7032,0x196146a60362c14,0xa14eb770326146a8,0xeb6032614eb7036d,0x603259148c703614,0x7032148c7032148c,0x39897026da1453d7,0x32614c989802614,0x989703261409898,12820]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 2052 [0xe24240e2762df6c2,0x26c026c002306000,0xe41e624b231e21e4,0x326244226c244e21,0x2dfee2cb0e2466c2,0x5e28c0df400fe258,0x44b2e242262e2be4,0x23b9e21e41e61e46,0x5fe23b0e23b223b,0xb1bbb4b1b1e65e2a,0x226226b1b6b1b6b4,0xba4ba7e66af2e2bb,0x2200e205e21b5e24,0xb1e67e2a04fe21bf,0xb6b1b6b4b1b6b4b1,0xb2282258f64e26b1,0x4240e24ba4ba7e64,0x24060026cf6c0e2,0xe23e42249e26c002,0x4b4b0e242624b4b3,0x46646646221e41e6,0xb40e67b48b48b47b,0xb43b6643b664bb63,0x406641e2df604663,0x464646464643e62e,0x44bba46bbb464646,0x6bb4e66b46b46446,0xbba0e4bb2e644f5e,0x242582df221e6bba,0x6c3e242426260e24,0x623e43e242e206c2,0x4b4b3e24b4b0e242,0x2423d1e21e43e646,0x2fb042306000e24,0x242e28d2df9d2df2,0xf232623e46c26c0e,0x41e6464ba3f3e293,0x2fe246e2cb9e21e,0x242e262e2be45e24,0x1e41e61e4644b2e,0xe27b20b20b27b20e,0xb25b0e2623b03b07,0x8e200229c200425,0x41e200220043e20,0x21e0200204404e40,0x1e20443e04406402,0xe23b27b20b20b27b,0x3b2623b23b0e23b2,0x3df2023b25b25b2,0x5e242e26ce200e20,0x61e4641e243e2be4,0xe20b01b01e21e41e,0x24e03e1b1e021b1,0x23e01e21e03e2002,0xfa00b5f2e0a9f2e0,0x3223305fe028e077,0xe30e20e060e360e,0x2320053530060e36,0x323230020e02323,0x1b66001b62332023,0x2020e02201b1b01e,0xa6606023033236,0x2df2e0aa060e0b8f,0x92df21e0b33df8a,0x4b007b00b00b07b0,0xe0cb05b05b0cb1e0,0x64b6645f6964b60,0x1b61e04b64b62b2e,0x4b4b94b4b91e069,0x97b1bcb0b3b90dfe,0x1b1b490b1b3b7b3b,0xb97b7b1b941b4b9,0xb90e1b7b90b0b1b9,0xb1b4b91b1b4b91b1,0x93b0e1b4b1b1e4b1,0x91e4b991b1b0e93b,0x1b91b4b1e1b91b1b,0xb91b1b91e6b2b90e,0xb91b91b0e91b91b1,0x1b2b91b1b97e1b91,0x620e63e2290df1e6,0x3b1e62b66e3b1e62,0x2b62620e6221e60e,0x262262626262b5e6,0xb2b9266262626262,0xe3b2b92b92b2b92,0x66060e01e2b6262,0x46b6423320e04b,0x4b600906b06be02,0x4b02b000e3b00620,0x6b6b0200606600a0,0x620e61e035f83e02,0xf3e6a660e21e621e,0xb66262626621e645,0x626262a1e63b23b3,0x5f62626266266262,0x6cafa667e1b3e625,0x61e24ba4ba6b3f6e,0x21e66e3bcb0e3b1e,0xb91b1b91b1b90efe,0xe2faf224e3b1b91,0xb91e61e4b1e20e3b,0x5b3b5b2e3b7b6967,0x6caf6966b669693b,0x5f6eaf69686644f6,0x3e3b8982e9691b63,0x621af95cf94b64b6,0x64f82df263c33df3,0x60c461e0220046b,0xb366364ba4f60fb6,0x2021c2e655f2e64,0x2026b96b96b6b0e,0x64b271df620e620e,0x3b63b666f0e6eaf8,0x224ba4ba3b2b42f6,0x20e01e2be03b8e0,0xaf01b4e07e2002,0x1b21b1e200b5f01b,0x24e078fa0023e03e,0xb07b0e060e027e0,0xe03b03b0207b00b0,0x5b5b005b060f2b4,0x2626262003b03b2e,0x1e0626262e020262,0xb1b91b2e01b02662,0xe062e022e01b1b91,0x3b0df2b1e015f2b6,0x60201b01b0602be0,0xe03b0df2b0aaf2b0,0x58f2297f21b26b22,0xb1b20226f0a22b22,0xf2b1b3b0df2b1b21,0x2b002bb2e01b8088,0x3df81e3221e3020a,0x303e390f1b1e342,0x232035353030e273,0x2323232323232323,0x7667a21e3a232323,0x337281b81ba1ba1b,0x2a223363fa223372,0xa6767676733a233a,0x2af83e81df82e31e,0xcc3cc37d63fa7373,0x3838383a37373838,0xa8cc8cca88a877cc,0xcacca756f74cf7a7,0xe3cb03e37d00fe3c,0xe34af3e36d6e39c4,0xcc38cc8cc1e81e74,0xcc872e3735e782e3,0xd3cc2e3f9f3a3cc8,0xcb0a03e1b1e23836,0xe2002020e01e2ee0,0x1b0f81df01b8e03,0x27e021b1e20077f,0xdf0e078f2e060f2e,0x4b0b4b6e022e09c0,0xb4b44b0b4b7b4b7b,0x41e4b6f1df8e1df4,0xb4b0b4b7b1b4e1df,0xb4b1e1b2e4b7b1b0,0x4b4b1b4e4b0e1b2,0x1b1bbb4b4b1b04b0,0x5f1b1b4b4b1b3e4b,0xbbb1b1bbb1b0e4be,0x4b1b4b1b7c6bf7f6,0xe1b4b1b1b4b4b1b,0x4b3e1b4b1b4b1bbb,0xbbb1bbbb7f1b1b4b,0x2bf24b2a62df24b1,0x31e624b41b1b41e2,0x220a0df1b3e24b44,0x4b26002d8f224b1b,0x206f1e202d6f0d8f,0xb66224b24b20e1b2,0x2df24b2fa2df20e4,0xe624b41b1b41e2c7,0x21b21b2e24b444b1,0xb0df4b2bb620e01e,0xc2f24b1e202fcf04,0x262621b1b21b1b22,0xf4b4b66224b0e24b,0x6f25f2772df08fc8,0x5f4bd72df872df9,0x5f4b1b4b4b1bc5f2,0xe4ba4b972dfbb664,0xb21b4b24b4b1e2a0,0x4fadaf627af624b1,0x2aa1df98f24b0df5,0x262621b26b25cd1f,0xc53f236fc3f2a24b,0xac0df4b1b1b661b5,0x6fa81b81be5f4b1b,0x6bb6bb6ac0df4b6a,0x4baa4baa]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 32 [0x6b8970326146b898,0x32610a489803261,0x614897326da14897,0x9770326148980219,0x2610a8977a032148,0x1469803261469703,0x6970321469670326,0x262c1452d8703214,0x70d803261452d703,0x591470d770325129,0x77032591470d8032,0x1429d8032591429d,0x3d9514dfd7703259,0x21d8032591421d70,0x951421d770325914,0x33a28514f4d903d,0x9397033a2514f4d8,0x2614a939702614c,0x4293990261429397,0x325129398703251,0x397032514c0d3987,2495497]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 2067 [0xe0a82df21e0c6f20,0xe04b042e020404b1,0xb0e2d8f221b24b21,0x24b4b22bb022e024,0xb24b21e04b0df4b2,0x21e024b0e2c5f224,0x1e00e4b21e04b24b,0xc6fa82df004b1e02,0x8e04b0040e04b0e0,0x24b24b20e04b0e04,0x4b2bb2e024b22c5f,0x1e4b21e065f4b24b,0xbce02de03e4b1e02,0x4b0220a82df25e04,0xe04b04b2e04b04b0,0xe4b96f4b25f1e4b1,0xb4b1b1e01e4b1e02,0x21e4bd8f225f1b4,0x1e01e4b1e01e4b1e,0xe0200cbae04b1e02,0x1e21e03e21e01e25,0x3e1b1e021b1e23e0,0xee09c0df4b5e0200,0xdf61e0e33df0b2df,0x7b08b08b07b0b82,0xe03b0e0bb03b0bb0,0x61b66b62e03b03b0,0x5e0a6bb66bb66a6f,0xfbb1b6bb1b1b20f6,0xb01fe04b0bba1b20,0x3df38e04b0062e04,0xb04080c82df200f3,0xfc3f220e08042e0f,0x5b0df06f93f36fc2,0xffbfb0e02005b0df,0x81b81b08f7f5b0d,0x24b46f5a1df2021e,0xba4ba84e04ba2f4b,0xb4b2e04b01fe0204,0xb1e01e4b1e01e4bc,0x3e4b1e01e4bd5f4,0x6e04b00fe03e4b1e,0xe0090dfa82df004b,0xb8e04b004b0e04b0,0x96f2e4b0e04b0e04,0x4b1e01e4b1e01e4b,0xe04bde03e4b1e03e,0xc6fc6f4b4b2204bc,0xb0b4b7b4b24b204b,0xb63b62e4b7b4b0b4,0xb4b5b4bcb4b2b4b3,0xe26cf4b04bcb4b5,0xf4b3b1df24b24b20,0x4bea1df24b24b2e8,0xf24b4b24b4b26262,0x64b4b22e4b26c2e2,0xb6bb24b6bb28e4b6,0x7f24b4bfb1df21e4,0x6bb64b4b6bb0e4bc,0xdf38c1df21e4b6bb,0x3348843d23bf0f33,0xb084308b2df00a4f,0xdf3bf4b1df0e202f,0x1dffa1df3a3f37b1,0xe6c26c201f01f0b,0x1df01fe1ffbe1ffb,0xf77db1df84b84bba,0xffbfb0c1df33271d,0x34b1c1df2c1df2a2,0xb01f3c1df33f324b,0xf4b224b84b86bb6b,0x3b1df4b9c1dfcb1d,0xb4bbb4bbb2e4be8f,0x4b7c1df4bcb0e4bc,0xb4be1fe1f4bfb1df,0xb01f01fbb80f80fb,0xfe2ff8f01f01f4b4,0x4bbb4b20f4b09f81,0x4bca1df4b4b01f4b,0xb4c1dfbbe1f4be1f,0xfbb80fbbbb01f4b4,0x3a3f4b01f4b01f80,0x7b1df4b1df3ac1df,0x7071dffbe1fe1ffb,0x9ce2ffb303eb1df7,0xc1df0c1dffbfba2f,0xe1f3fb7d7d1c1df2,0xf3fb301f01f37373,0xb1dfab1df9b1df01,0x9f32b1df382ffbb,0xfbfbe1f77fb2b1df,0x2efbda1dffbfb01f,0x1fe1ffb4b3e1f34b,0x1df701ffb75c1df0,0xbb380f3bb77fb76c,0xf34b301f2efb80f7,0x2082f81ffb4bfb01,0xb023b5d20901b020,0x3b04b3b03b3b03,0xe1b21b1b2203e2,0xe020e02025e020e,0xe02b2df0e02b2e02,0xb07b00b00b07b020,0xb03b0e03b0e04b03,0x3b05b05b03b0e03,0x224d1df21b26b20e,0x21e0a22b21e026af,0xdf2b1b1e021b1b20,0x8003d1df2b1ba01,0x310131310aee02be,0x43310151fc1fc2e1,0xfc7c119b1e1db322,0x2e232e2110e3fc34,0xe280e2620202e20,0xe21b3e202525202a,0xb6b1b86b1b3e602f,0x1e286e26b1bdb1b6,0x2230e28dbdb85e6,0xf320550828260022,0x30e230e230e27b2d,0x2326b331b6b86632,0x204e2833863360b3,0xdf622023c04e231e,0x25202a0e2a0e25b2,0x1b3e621b07fe2025,0xe61e2a6e24e1ba1b,0x701e23220221ea5,0x2055082826b2df62,0x3230e230e2b01df3,0x26b331b6b8662322,0x122833a63360b323,0x499141260909268e,0xfe1095959092b91e,0x4942e14166496404,0x2b61e19948942b0e,0x2b42b5e196969944,0x37260e0263737264,0x1b80e1ba1e1b2637,0x67660051b51b001b,0x7076766006006676,0xb0e01b1b66776606,0x1b1b81b0a2e1b01,0xb067087671b66006,0x23320a83e01b01,0x5506b86b876b2332,0x1b71b557557876b0,0xb660e060676b0766,0x1b71bbcbc86b0706,0x7073b0076b876b77,0x61e0268e166877a0,0x919b0e19b19b0e12,0x1005959002b91e49,0xe19b166006404fe,0x948902b0e494119b,0xe11e090402b61e10,0x930e91011002b405,0xdf6b98d1df77bcbc,0x173000e3100190b0,0x101c2b2b1c9b3971,0xc3180df0e371e301,0xdf0e30b30b97737,0xb833ebeb280df58,0x73373180df0b30b3,0xb1b36b37c38b8b8,0x40b1b0b1b7b1b7b4,0x31b1b41b1ba2e47b,0xb4a4a1b41b41b1b4,0xb0b1b1b7b44b1b1,0x1b0e47b7b1b40b1b,0x7e1df0e1b2f1df8e,0xb41b41b441b1b3e4,0xb46b6b49d1df6b41,0x1b41b1b41b1b41b1,0x7b40b9ae1b41b41b,0x1b2b2b2e47b40b2b,0x2b941b49943b93b4,0xb90b97b40e1b42b4,0x1b4b94b2b1b97b40,0xb2b96b2b2b90e41b,0xb1b441b4bb2e46b2,0xbb1b46b46b41b441,0x2b42b9492b41b2b4,0xb1b2b91b6b1b92b4,0x86b1b91b2b9bb1bb,0x8c2e47b40b87b40b,0x46b49d8408046b8c,0x40cf6fe6f4848b0f,0xf1b6b7b40b80b87b,0x7c1b6b4b7c4bad1d,0x42b47f1b6b1b6b2b,0xf446b46b46b46b5e,0x49d6b492f44f6fe6,0x9d6b46bb0f46bb0f,0xc6bcd1df2e6b8484,0x10db406b47f6b7c7,0x87c8e6f1e4558133,0x7c000e7c0dbdb044,0x7c0550fc7cfb117c,0x7cfb9b1e41e84c55,0xc7c7cf6ffc7cfc1e,0x7b0b00b444c4c7c4,0x417b07b0bdb0b7b4,0x400e411920024414,0x1b9b0b0b9b1e40db,0xb5b491b1b91b0b0b,0xe1df46b1e42b5e45,0xb47b47b40b499440,0x1b441b8e47b40b40,0x440b40b0b447b9e4,0x51f1b1e41b447b7b,0x1df0e41e1df1b1e4,0x41b3e42e1df0e43f,0xb5e41b2e43e1df7e,0x1e1be5f8e1b1e41]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 32 [0x4f9397026149a397,0x8703251f93980261,0x143970325162d439,0x7026da143970262c,0x6143970280d61439,0x4397702614397028,0x3259143977a0261,0x1439970325914398,0x3d9514397703285,0x439870325b514399,0x5a2514397033a251,0x4398705a25143980,0x591431d7d0d03251,0x77032591431d8032,0x14efd803d951431d,0x325129dc8d0d0325,0xdc7703251f9dc870,0x325914dc80325914,0xdc870328514dc970,0x2514ffd70325b514,0xf6d703261400e703,206356]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 2056 [0xb6e47b40b47b40b4,0x40b47b9e49443b43,0x41b0e44b0e47b40b,0xe1df0e419f0e42b4,0x2b5e4bb7e41b7e40,0xb1bbb1b91b1b91e4,0xb47b40b41b91b9b,0x9e46b440406e47b4,0x4b0e47b40b40b47b,0x42b0e41b0e41b0e4,0xe46b3e44bfbe48c4,0x4414419e6b1e46b5,0x5805500e41182002,0xd1df4c47c0e48445,0xc8444bf46b1e484f,0xb112b0e32b10e487,0xb0b00b7b07b0bdb0,0x11960062b2b7b2b7,0x9b1c4c1e905500e9,0x491b0b0b1b9b0b0b,0xb4a1b42b5b5b2b94,0xdcf2b6b2b92b92b2,0x1b4b2b4b2b1c0e2b,0xb3b3b7b1b0b91b2b,0x3b1b1b7b93b3b0b1,0x4b2b991b1b0e93b9,0x6b1b4991b1b94b2b,0xb1b91b6b2e1b941b,0xb1b0b97b91e6b91,0x91b1b90b97b1b7b9,0x91b91b0e91b91b1b,0xdf1b1b91b1b91e1b,0xe1b3d1df1b1b95f1,0xa4ba1b91b92e1b92,0xb7b1b0b1b1ba1b4b,0xb7b1b0b1b0b1b7b1,0x4ba5e1b01b00a1b1,0xb41b6b1b42e1b4ba,0xb1b1e6b2e1b6b3e1,0xb1b7b1b0b1b0b1b7,0x1b51f08fe1b0b1b7,0xf3e1b4b1b1b88f2e,0xb4b4b2e45e1b9e1d,0xb7b40b4b434b4b41,0x4b41b4bb4b7b40b4,0x2e1b441b4e44b44b,0xb1b46b46b4bb41b4,0x7b40b4b7b41b4b44,0xb4bb1b41b4b40b4b,0xb1b4b2e1b0e44b44,0xb6b0e4b1e1b2b4b4,0xbbb1bbb4b4b6b0e4,0x993b93b2b1b4e2b1,0xb997b90b2b7b2b0b,0xb92b2b91e2b991b1,0xf1df2b491bbbbb1,0xb91b51f1b92b942b,0x9bb1b97c6b29f6b2,0xb97b90b97b91b2b,0xb92b92b92b0e92b9,0xb1b94b91b1b4b2b1,0xb2b2b9bb1bbb1b91,0x2e41b1b2b951f2e1,0x4ec84089c46b0c0c,0x87b40b848481d46b,0x46b3e1df2e47b40b,0xf446b46b49d1df6b,0xf8ce6ff6fe6f444b,0xb1d46b1d4ec6b4f6,0xb87b48484ec6b46,0x7f6b4c2e6b0b87b4,0xcae1dfbe1df1b6bf,0xdf4bba1df1b6b4b4,0xb4c6b29fca1dfda1,0x2b4c1b6b2bfe1df6,0xe4b1b4e4b0e41b6b,0x4e4b1b1bbb4b1b00,0x1b7b4b0b4b7b4b0b,0xbb1b4b4b1b1b4b4b,0xd1df6b4c6bbb1b1b,0xed1df4b40e4b44bc,0x4b1b1b4b1b4b1b1b,0x1b4b1b4b1bbb0e1b,0x1b0b4b7b1b0b4b7b,0xb2e4b1b1b9e1df3e,0xb1b1b2b4b1bbb1bb,0xa2a3a3a2a2e1b4b4,0x1baa21b3a3a21b8a,0x5a5a0a0e1baa01b0,0x1baa1b1b6b6b1b0a,0x1b86b86b2ea1b1ba,0x1baa1b1ba0e1ba2e,0xdfa3e1b81b81ba1b,0xa1ba1baa1b1baae1,0x21ea1ba1ba1ba1ba,0x6bcc008233288233,0x855a558a8a05506b,0xc84c6b86b1e8cccc,0x81b81b86b86b8cc4,0xb4c886bbe1df86b,0xcc8a8a8a1b1c1b1c,0x55a500bc406b6bcc,0x142ba9a6b9a29f2b,0x9424040421e412e4,0xe404545403e41414,0xf46b41e98e42b0bf,0xb91e496b96b2e4bc,0xb55dc47481e42b92,0x1c91c1b91cfe1df2,0x1960062b2b13312b,0x30b7b37b0b1c0b91,0xeb2b0997b2b7b0b,0xb7c1c2b2b1e91c1c,0xb92b90b9b0b9b2b2,0xb20f0b1b0ba1c1b2,0x492b2b0f1df2b6b0,0xb5b5b2b5ba2b1c49,0xa8a44343441b44a2,0x9ba9b4aa4a4aa4a4,0xa4a3e45a54a9b45a,0xa4a48484a4a4a4a4,0xaa9b4aa9b4aa4aa4,0xaae1dfa1b2ea8484,0x41c0e83344dea1ba,0xe8455a554a5540e5,0x848481c4c84c4841,0xa86bbe1df86b8484,0xca1cc01df4c8a8a8,0x2441441445b44a1,0xb80b05500e411920,0x7b47b0b50b7b57b0,0xb9b0b9b1e42b4e4,0xb1b0b1b4419f46b,0x445b45b41b91b0e9,0x30e00e520e030e0,0x1b0e0a0e088e020e,0x86b86b5e01b6b6b,0x81b81b1e01e1b055,0xb881b1e051b0e500,0x5500553e0550881,0x8082e02030552030,0x500e5088006b5050,0xb500e8551b0e50,0x801055855805505,0xe0901018e00e510e,0x45e01e40e080e040,0x1e494943e058501e,0x552e082e0540e500,0x1055005502b4490,0x8448711720025510,0x557554549b545115,0xb50b7780e50b50b4,0x558b58b87557570,0xc7c7117300355013,0x82e357c5155fc7cf,0x7c55fc7c770b5353,0x51ebeb11e53fc0e5,0x158448fb11820025,0xf58531e8ebeb5451,0x80e54550e8fb7f1d,0xe526b00e326b1e58,0x7078826b00e326b0,0x508a2e8a83b2df80,0x373e36b336b06b1e,0x36b3556b36b36b37,0x6b86b7790f6b6b1e,0x373781e56b886b88,0x8783556b836b386b,0x3285587558f1df7,0xe51e870072032552,0x30e53381e31b56b1,0x383e56b558877335,0x1055855875570b53,0xf0e5bcbc910fb101,0x551001556b7c8f1d,0xb10b1170b70b6006,0xdc97dc0e1779b743,0x34343301101c2b2b,0xc770b7740b70b40e,0xdf0b70b7556b0dfd,0x5dc78b8bdc557bc0,0xb30b39b30e05575,0x30e0cb0cb0e09b3,0x109b02b35b35b0e3,0xe01e35e01e39b010,0xe204fe02b6e01e99,0x7b220b20b0b227b1,0x202a1f2b2262e27b,0xf01e2603df103df2,0xb1b91e608fe21b2d,0x35e21b91b91b1b91,0x7b02001e2b7e61e2,0x7b7b000b00b0b00,0xf0e03b03b3b1e020,0x20e07b0dfa007a2d,0xe01e23e01e21e07e,0xbfe03e1b1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 32 [0xdc9703261429c98,0x321409c97032643,0xb4c9802613c4c97,0x80219614c9703261,0x2614c980328614c9,0x987032614c98ca03,0xb1d4c977a032614c,0x703280d61c970326,0x261407d7703261c9,0x5d7032591415d703,0x261410e770325911,0x7b2b70321420e603,0x325425d2b703254,0xc42b803514f1d2b7,0x251c1d42b8032514,0x42b802196142b703,0x325142b8fc03251,0x2b73b0325142b84b,0x252a42b7032593d4,0x30e7039c2512b703,0x25147917d8032514,3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1670 [0x2001e2390df32002,0xe2b0f422e0f6b1e,0x22df20cc0df82600,0x375f230022e22dfc,0x31e2cf1df232436b,0xb6b2234e2a343636,0x266e20b1b2266326,0xdf0e2372dfa2260e,0x645e2472df0e2572,0x1b41b41b441b4464,0x61e236e2af1dfee2,0x2cb0e24a4a3e6446,0xe2672df2e24226be,0xce40e207f00fe23c,0xdf0e21e41e61e46,0xa2df1b1e2cba22dc,0x263e2372df1b1e2b,0xdf0e2aa2df0e260e,0xe2ef1df03fe29a2,0x21ea3e6232e23e1b,0x21e65e21e1b1e61e,0xdf1b22e3fca2df0e,0xdf22472df1b22ea2,0x29a2dfa26002672,0xbfff1df2e2ca2df0,0x22102df002df6e22,0xa44a1e61e241b1b4,0x6aa1e622321b1b22,0xb668b68b8b667b1e,0x9663b63b3b4e67b7,0xe63b63b3b1e6a1f,0xe62e2df6066a2df,0x4e6402df6e6aae60,0xe61e1b1e61b63e1b,0xf1b5e61ea6a8e632,0xfbb6002662b96640,0x63b3b60062626f2d,0x1e606ce2df0a1fa6,0xf663262602dfbb32,0xb620e1b41b46502d,0xa6bb766262df1dfb,0xdf1b1e26bb3e6a44,0x60e2572df1b22523,0xa2df3e2aa2dfa262,0x802df2e20ca2df2c,0x24b902df1e2b02df,0xe2321b41b41b1b1e,0xc6b3e24a40ea5e63,0x3d826000e21d422a,0xa2df022703dffb20,0x2c6f31e24b32002d,0x323231e207f22323,0xb3346b6b3232e232,0x30e6ea1df33e2326,0x980df1b3e2433a63,0xf4b26000e24b1b22,0xa2df4b202fb0d01d,0x4b4b0e2a02df1e2f,0x2261b41b41b1b1e2,0xe4b3e64b24b0e24b,0x263e27b1b4e24340,0xdf0e2ba2dfa2260e,0x3fe2ea2df0e2523,0x27e1b1e64e2c02df,0xb9e21ea7e61e233e,0xe69e2dc0df4b3e2c,0xe24bbe236e27e1b1,0xc02df6b21e4b7e60,0x623d07f2af1df6b2,0xdf023d3def1df862,0xdf002df2b02df802,0xdf2bf324b3020102,0x666b26b6b2c6ff33,0x1df86bec0df86b6b,0x2628336b86b86b9d,0xf206f2a02df20e36,0xf4bfa1df24b3302d,0xdfcc6402df80b1d,0x3376d4f6502df6ec,0xb9e2cc338cc8cc86,0x220e07b20b20b27,0x224b23e0623b03b,0xe02df202e2008e20,0x441b4460041e2022,0x22e021e02041b01b,0xe0a43e064066002,0xe02001b0e01b0e02,0xe28b0df0e0a0e0a8,0x1e01e23e01e28e01,0x4fe032e25e01e1b,0x29c32e0d33df6e03,0x31e086b86b1e0233,0x3323f02df21e01e,0x2e23b22001e305fe,0xe27b20b20b27b23b,0x2a1fa22623b23b3,0x642408fe200e2bb2,0x1b41b41b441b4464,0x660e2bb2272262e2,0x11e01e14a4a3e644,0xe402fe15e05bf01e,0xd3f9331e05e11e01,0xe62df0e32b334ae3,0x474745e3b62df0e3,0x75e32b05fe39492e,0xb93342b42b2e744,0x272df0e32b334ae3,0x474745e3172df0e3,0x75e32b05fe39492e,0xcb0e142b42b2e744,0x1e413311e30e1ae3,0x313131313e4111e3,0x35e42e3131311311,0x339cf40e31e45e34,0x43300344335c0df4,0x2e3410e3103eb043,0x144171141e31e434,0xf9335eb0e3443433,0x3003172df9332a2d,0x1310e3eb0032b373,0x4171141e349942e3,0x72b2b770e32b3314,0x998b78b8b997b789,0x72e63b73b9667b7b,0x9973e2df907f0f99,0x2e6966973e676760,0x63e9665e96996767,0x9a6a6966a66376a9,0x3df91e3696928f5e,0xb372e3272df93362,0x11e30eb3eb551e32,0x10e74e32b9494313,0xdf43e341412b2b14,0x5534342e34433680,0x32e431311e3043eb,0xb93341414414172e,0x96bf0e939f0e9e,0xa2dfeb905502b1e9,0x692b949431312ba4,0x1412b2b1410e9363,0xb30b0e39b92e3994,0x23df0e32b3371e30,0xe708fe32a2df0e36,0xb5e75e32b2e35e91,0xb0e3e01df82e31e2,0xdf0e3a3341e30b30,0x8fe33a2df0e3f23,0x3a2e34eb482e4747,0x7be34a4a2e74475e,0x371175e30e1cb0e1,0x6e32b5e31135e91e,0xe10e317171717131,0xb99b45e11e2b1e30,0xcb0cb0e09b40b90,0xe1005050e01e1410,0x11e01e41e11e004f,0x171e05e15e02b01e,0xb13313b105440401,0x5b14423327b8b8b7,0x4412df2e4311315b,0x2e40e047400790e,0x72b0e471e4074]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 32 [0x14b5d703251440e7,0xe703251450e70326,0x51479a9803251460,0x9703261429a98038,0x149aa9703514c0da,0x9703514c5da97036,0x9d14a9703514f1da,0x703859b14a980353,0x32614a98038614a9,0x4a970325914a9770,0x32fb14a9703281d1,0x4a98033a8514a980,0xb038514a98703851,0x4a9703d1d514a97a,0x360d514a97035b51,0x4a98fc032514a980,0x2593d4a974b03251,0x4a9703252a4a9703,0x33a851a9705c325,0x1470e703261449d7,0x3851459d70325]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1899 [0xb2b0ba0ba9b2b5e1,0x3b0e100cb0cb0e09,0x5b05b0e02e13b1,0x1e2b1e11e004fe1,0x5e05e15e0a01e11e,0xe07b00b00b07b03c,0x5b05b3e020e04b0,0x1e0363636360e02b,0x91e0692b61e03636,0xe30bfe02b2b92b2b,0xb3239b30b30b39b1,0xb35b30373323cb3c,0xfe3135b35b313035,0x5e32b2e35e91e706,0x30b39b1e31e2b5e7,0x323cb3cb3239b30b,0x3132b35b35b0e373,0x91e706fe3139b39b,0xe2b5e75e32b2e35e,0x172e172e13b13b11,0x3b6997749f2b7717,0xb011004742b4063b,0x72b171170e17107e,0x3b2b033b03b0e011,0x30223624363003b0,0x406b032e06030634,0x402b000e3b002060,0x606b6b022e0200a0,0x4fe13b113b113e0,0x3fe19e03b0e13b,0x9e0512df2e01e41e,0xe243430e3bcb0e3b,0xfe20e3b636343431,0xb7e402fe2512df01,0xcb13b111e41e20e3,0x13b4e10de13b101,0x1e004fe19e03b0e1,0x13b119e02b2e01e9,0x3b8e139e13b131cb,0x1e11e31e43b0e131,0xe41e300fe100e404,0xb10b3e11e45e3435,0x3b10b1cb0b3b1e10,0xe13b1313bce132e1,0x2e41e35e41e300f,0xb2e11e45e34300e4,0x71e170e170e13b13,0x463b3b61e17171,0xeb7072b72b04947,0x2e69690e3b1172b,0x6969202b911f2b66,0x2b6602b9ee2df660,0x2b262b2b201e696,0xb606712df02b62b6,0xb2b92b2b90990692,0xb2b06bb2b0092b02,0x3b2b02b006bb00e3,0x6243630e02b2b00e,0x6033663063430e23,0xb33b2b333b03b0e0,0xb0e0202360202363,0x363200666b3346b6,0xb366712df66bb362,0x22433a3b33b33b2,0x2331e060e360e30e,0x53530060e360e32e,0x20e0220022323200,0x62332023032320,0x201beb0a1b6b1b6,0x606023033236230,0xe0aeb060e0812df0,0xe2331e060e360e31,0x53530060e360e32,0x20e022002232320,0x6006233202303232,0x32362300209901e9,0x60e090060602303,0xb60b61b61e02b2b,0x6a62e20b60b62266,0x200565600668b68b,0x6262020e03e2626,0xdc96600660062026,0x2600209eb0a6b91c,0xf0060602601c6266,0x2e10aeb060e0912d,0x110115013b13b110,0x1710103e10101717,0x612df70977901017,0x2b2e102b3b03b03b,0xe152e13b113b72b7,0x13b5513b13b1151,0x90eb0100e170e101,0x2df71e0712dfdc77,0xeb02e13b03b03b81,0x900e5900112b771c,0x10eb0400171700e5,0x2b0e090092b00717,0xb03b03b912dfeb00,0xe0901e2b6beb0e03,0x19591910e9002e90,0x2e90595902b2e9,0xeb01e2b9910e9199,0x90909906e90090eb,0x3b0993e090902b90,0x3bae102b2b03b099,0xb8e156e13b151cb1,0x1e730037e13b1313,0x302b3030309901e9,0x3b0e13b11e71e030,0x90b90b991e02b2b0,0x190b90b0b10e9009,0x2e90595902b2e9,0xeb01e2b9910e9199,0x901e9000e90090eb,0x1e090902b9090909,0x2b2b03b0993b01e9,0xb32b372e39390e30,0x1510e3eb55350e32,0x313370e31eb15b53,0xb23b20e32b949431,0xb73b43b990e79973,0x34342e301012b2b3,0x10e3eb553434342e,0x13340e31415b5315,0x7eb3b23b232e4313,0x101443b43b43b947,0xb0e3930b30b5e30,0x38b38b0e371e30b3,0x7be31c0e31c0e32b,0xe32b2e35e91e79e3,0xb3e31e2b1e792e75,0x30b30b0e31c30b30,0xe3a37b37b0e341e,0x479e37be31c0e31c,0x1c2e34eb4f2f2e47,0x4a1e749f774475e3,0xb080e00b00b3e04a,0xf2ba2b7b2b7b2ba2,0xe01cdc0b2b0bdcf2,0xdcdc8a2b2ba2e08a,0x2fae01c2e01c6e08,0x7175e02ba2ba7e0f,0x3b1011011010101,0x5e011011017173b1,0xe0b12df6e02e9779,0xb0e11e00e15e02b2,0x3b022e0110072b72,0xb00b00b07b0e03b0,0x5b02b3e060e0207,0x4242003b03b2e05b,0x21e042421e0201e2,0xe02b442b441e0246,0xb937375b905fe066,0xe09b90b90b99b95,0xb05b1e090e0cb0cb,0x979105b05b010e05,0x1e99e072b72b5e07,0x3b119e096e02b6e0,0x19ae158e15ce13b1,0x69969969e969969e,0xe12b3e969699692b,123568]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 32 [0x4e0d8032547be0d7,0x32514e0d74b03251,0xd803252a4e0d74b,0x1a7b7977035a251e,0x70328547b7980254,0xa41a797703257b79,0x97702511a7970252,0x51f97980251450d7,0x3251c1d47987032,0xc147970325914797,0x3e3d28514799032e,0x7984b03285147990,0x9514797032f3d514,0x79805a251479703d,0x852a4798fc032514,0x977032514c798032,0x32591797732514c7,0x798033a285179870,0x33a2517977032851,0x51798705a2517970,0x74b325179774b032,0x703252a797]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1593 [0x70e37be3723df833,0x2e474745e3433a33,0x75e3a3e38de384eb,0xdf41e34a4a2e744,0x43437372e3443368,0x342e340e31a2df43,0x303e36e43040330,0x3fe30402e40402e7,0x406fe30a2df43340,0x82e39e45e342e39e,0x2e30b30b0e3072df,0x4fe3433a3370e37,0x34eb482e47472e38,0x4a4a2e74475e3a2e,0x3fb3992df83182e3,0x30d12df833e80c3,0xb0337707070e3803,0x3880e3ebeb380ebe,0xe30e7b9b1e7b8b7b,0xe41e305fe7b1e346,0x78d2b2e76e349e35,0x749437342b43733e,0xfc0df7d62df72b2e,0x42b437342b7b2b7b,0x72b37371c72b2e73,0x2b1e72b7b7b2b72b,0x2df4e31d9e31d337,0xe37b37b337b0e3f6,0xd6e384eb2e474741,0xb481e32e7447be31,0xb34337b337b0e34e,0x2e348e33e7b0b0e7,0xb5e41e38b8b2e7b4,0x9e8b349e38b8b7b7,0x23323e31311e75e3,0xfe15b335b5e33e1,0xe384db41e1233230,0xe133233232321e11,0xfe35b303cb05b338,0xa1e35b302e303700,0xaa441e71e34aa45b,0x84db474742e38de3,0xb92df433131e75e3,0x3e12002490df433,0x1410035530030e53,0xf31314142e131314,0x3344110e30e4e12d,0x315eb33b01331134,0xf9333a2df8330031,0x3a370033003b62d,0x31eb10e3100e3eb0,0x8b8b7b3eb0e32b1e,0x15b5b1411423327b,0xdf84e3aa770e3a33,0x1e30290f1b1e3823,0x3030e2730300e322,0x2232322323203535,0x382332a223322323,0xbeb6b1ea76672332,0x32323323a232328e,0xf84e31ea67676767,0x22c62df1b1e3923d,0xe270e360e3221e3,0x2e23232cc35350e3,0x382332a223322323,0xbeb6b1ea76672332,0x32323323a232328e,0xa23df1ea67676767,0xb23df3174704772b,0x77430574343d62df,0x790e4c23df2e4771,0x443b710e4171474,0x373145572e470e47,0xb7b8b7b473e43141,0x15b5b11e43232448,0xf2e41412b7441331,0x4042272f2e4d23d,0xee1045454048e122,0x24420e1022df2e14,0x24424421e15e41e1,0x3df83e31e45e1727,0x353cba5b337ae3e2,0xe35bce35350e35b,0xa474742e382e3a5b,0xe75e3a2e384eb4a4,0x33f23df81e344aa5,0xe3a37372e3e62df9,0xb51553131eb55350,0x3eb0e32b0e30eb33,0xb7b8b7b31eb10e31,0xa14147732320e3a8,0x792b0e7335b15b1a,0x43734a23df43731e,0x7c7b23df7a2e742b,0xc72b2e7341c43734,0x7740f8b40f8b40f1,0xe7a7b7ba7eb7a373,0x33a33df433437eb1,0x4340033003f62df4,0xe4001e3033443003,0x34330e4171141e31,0x4331e41e74e32e48,0xe3034de340e343,0xe42e3435e41e31e4,0x30ee31e47e346e35,0xd3e30302e3033d7e,0xebebcc1e81e71e36,0x81e35e78e36d6e38,0x73833cc3e3ccebeb,0x77077007370031e,0xb7737371e2b00110,0x77111e2b0e172b72,0x31e7172b0e712b71,0x8400770077011434,0x59f3737dd1a0df84,0xeb73e184487eb2e7,0xe31172b771c1c771,0xb05b335b3037311b,0x1171e300e3030e15,0x13dd2beb2e2b1e37,0x7171316e312f5e31,0xe35b335b0e317171,0x1fe32beb2b1c0e11,0xbebfb1e81e7de310,0x5e7be3f12df6e38e,0x8330c3fbebeb81e3,0x41e3043442e343e3,0x413e41412e78e37e,0x11435b0e340e3433,0x39e47e3433400fe3,0x31e41e35e4be346e,0xf4e3ac9e31d3318e,0x7b37b337b0e3a33d,0x34eb4ac2e47471e3,0x1e32e7447be3ac6e,0x337b337b0e34eb48,52]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 32 [0x1461d803251480e7,0x770325161d770325,0x490e29832514e929,0x326140929803251,0xa29803261435d298,0x32511a2980326149,0x429832614f929770,0x82d61429803262c1,0x703280d614298032,0x2614298021961429,0x977a032614298703,0x2fb1429703259142,0x429803d951429703,0x5a2514298034a251,0x980a0e3251429803,0x51429834d0325142,0x1d0325142984b032,0xa42974b325142974,0x9770326129703252,0x5a25129870325912,0x2d8032514b0e7703,52973900]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1749 [0xb49b4115b15b0e1,0xcb0cb0e09b40b4,0x50e02e13b13b0e1,0x11e00e1002fe1005,0x5e0401e11e01e41e,0xe131414111e05e1,0xe055403e11e01e4,0x410e45545b54aeb4,0x2e141144e1010141,0x12e0aeb003e40010,0x4112e4aeb400403e,0xeb3e00e10114e01e,0x12e0f3f4eb4222df,0x11084eb41e01e401,0x2e0322df6e0f3f00,0xf83e010101010101,0x104e1f3f4eb4422d,0xe05e15e040e080e0,0xdb40e100e180e040,0x1db44eb1e11e04eb,0xf01e11e41e11e0de,0xb3139b3e11e0522d,0x1db3431e1233243d,0x120020350115131e,0x1e13134e1db4481e,0x2df2922df3fcfc7c,0x231e21e43d27bf8d,0x4242e21e41e6205f,0x332622df620e01e2,0x227bf2e202d22df0,0x4b20465c2326244,0x20e01b06b0e82df2,0x426b2e200a085e0,0x26e06b6b020022ae,0xb3b020204040203c,0x2e242421e0404003,0x44020024e042420,0x1e1233243db3131e,0xfb17c15b1e1db343,0xf31015132e13101,0xcb0e01143110e37,0xe05e2de0200fe020,0xb02be03e41e05e21,0x21e07d2df21e0906,0x3b3b02200bb2002,0xb202003e200a04b0,0xe028e02006b6b246,0x23e04b080ad2df2,0x2323300804b2e022,0xad1df6c848402003,0xb232436b32304fe0,0xe20204b230201e24,0x23236e2a34363630,0x230e26b6b2330e,0x6600e2300202303,0x7b08b08b07b00c0,0xfd2df0e060e0bb0e,0x62e03b03b0e090e0,0xb6066e07672e6767,0xf09d86b9d86b66b6,0x8c2e035f01fe0b0,0x2e020ad2df04087e,0x37bf3fc3fb200804,0xe03fc370f1e036c,0x8334e6f70f31f02,0xe009f36c2317f320,0x1b080fb022043383,0x20e0a04b2e0204b0,0xcd1df6c323202002,0xe087e021e0848408,0xe01b0e080e00e522,0xa0e0cc8e020e030,0x50032327e032320e,0x6b86b1e02332520e,0x332317f22e05508,0xe505500553e055,0xb0e01b00b00b0e,0xe0a08b08b8e0200b,0xeb21e01e2eb2eb20,0x86b7e0520e500eb2,0xf22e05508e0f6b9d,0x554e05509d828e0,0x40e080e01510550e,0xe180e040e05e15e0,0x1e41e11e00e1506f,0xa22df01e1005850,0x50855007e100553e,0xe40401e128821e41,0xa4db2e4a4db5b400,0xe41150e142e141e1,0x4202022e44d449d0,0x4535405e142b22df,0x372e343835545540,0x35b415b301810307,0x81030143aa330c43,0x20e8484535338330,0x71717380302017f8,0x43db313550110557,0x5b11db3431e12332,0x41130e1531e131e1,0xf22dfdb2370f84db,0x51e105033e103020,0x1e120b0b240b0b41,0xeb19b2e1db8b8beb,0x85fc7c1e1552e151,0x81e105527cfc3550,0x2e34343551145585,0x5343853534343737,0x554455431515512e,0x7755705523553344,0x410e501514554151,0x4a1e12ebdb24ebdb,0x52e1511eb5b2e1a4,0xdf525c70f8554115,0x553581e105055032,0xee34334ee30e5110,0x2e34556e42e31551,0x5544552e43552e34,0xb0e39d30b30b3e34,0xb0e370e372e30b30,0x5f04fe3433a37b37,0x4eb47c2e47471e3f,0x82e74475e3e0f2e3,0xf6e0e82df6e04eb4,0xcfbfcfbcb9c2e070,0xffcfc70ffcfc1e0f,0xdf8e0fc33fb1e0f6,0xb1df6c33232df132,0x1f00fc33fb00fe02,0x505892df6e036e03,0xb4cfb1e01e39c505,0x3232df31e05e54cf,0x301fe51e0502e51e,0x2df80e3181030303,0xc7cfb7cfba535399,0x3030232dffb34c4,0x511e5771717553fb,0xb39b32e5fc3e5fc,0x23cb3cb3239b30b3,0x35b0e3433b33b0e3,0xe3130b50b513a35b,0x1b6b1b1e72e31e5e,0x2e36b2e36b551b6b,0x557c5587552e7355,0xbc711363b3b61001,0x2b773b3b71143738,0xbc43734dc71551a7,0x70b70b40b4557738,0xe788b8b855740f0b,30032]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 32 [0x1410d7703251c2d7,0x7a03261410d80326,0x51d90321951451d8,0x1451d73b03219514,0x3b03251451d80325,0x32514e9732514e96,0x14e977032514e980,0x1e9703251e967325,0x32511aa2d870325,0xd841d032514a2d87,0x1471d87032511a71,0x770325171d770325,0x49ac0d8032514c0e,0x7032614c0d703261,0x1409ba7032514d0e,0x4ba6032614ba7036,0xd80261409bb70361,0x1420d70326140920,0x703254f1d7b70326,0x32547b703254c47b,0x32614e0e74b0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 2081 [0xb0e5133e5ac01fe3,0xe81e71e3cb10b550,0xac2e350b550b4e51,0xb301fe51e77e51e3,0x7b4b0b30b87b34b4,0x3b62b322034b4b22,0x85b35b4ba32b73b3,0x200e2e3f732df03a,0x2323224b24b22323,0x2394f2832df32323,0xf4b4bbb664b24b4b,0x84bed1df4b4b0d0d,0x4b24b20e3626284b,0x60d0df4b6632dfbb,0x1b0e4b84b86bb6bb,0xb00bb204b21b4b4b,0xe202fb04b04b4bb,0xb24b4b32fbfb4b4b,0xbb0e4b2532df27e4,0x24b31e4b64b6bb4b,0x3b3b67b8b8b7b772,0x3b71170030071136,0x1790e170e5b7143b,0xe80e7386f2c73737,0x877932df87373773,0x90097877dd5580e7,0x8a32df2c7dbeb1a0,0x30b30b39b30e5dd5,0xb0e323cb3cb3239b,0x135b35b313433b33,0x2e31e5ee3131e513,0xdf2e3855dd1e81e7,0x87552e73552e32a0,0xa00a9ebdb955dd55,0x515db1e5a00a9009,0xdf855f01df3e5db5,0x11df35582a0df2a0,0xd557587552a0df50,0xe1200248841e155d,0x41e12002de184481,0xdf020c32df21e11e,0x9b41e101155e11d0,0xcb0e09b40beb0bdb,0xb113b13b0e100cb0,0xdfce1adb5b45b4ae,0xe100e1b6f0e1442,0x1e12df0e1b9f8e10,0x1e41e12e02e152e,0xd32df01e10045850,0x45009e10e05053e0,0xbdb40e1515110085,0xe1db44eb1e11e04e,0xe13132e101013139,0xdf85540550051053,0x5142df5005500e32,0x1455805505e10505,0x120024ebdb41104e,0x2003fe1db44eb1e,0x833535431e41e120,0x3223020f32df21e1,0xd0df3002505042df,0xfb6f433535839e11,0x12e0b6f7d1df342d,0x2dfb9fb9f122df01,0xfb6f0112e01150b3,0x100550fd1dfb6fb9,0x100552e0542df001,0xebdbeb0550151010,0xb222dfeb0114e0db,0x4e1505192dfdbebd,0xe54cfb4cfb0112e0,0x1107f1df2e5b6f2,0xdf502e51e0642df0,0x51510100502e5742,0x42df2e5115511051,0xdb41db0e1b9f2e5a,0xe1db4431e1233248,0xe15c101fb17c15b1,0x70fdb1e1db0e1dd2,0x1e144db811dbdb5c,0x24cdb248db42e1db,0x1fc15b2e1a55a1e1,0xdb40e10db2e1db0e,0xc42dfdb25c70f84,0xe10a00ea3e10db02,0x4331e1233248db40,0xdf131fb1fc2e1db,0xdb4db1db1332e159,0xd42dfdb270f70f84,0x83e1111dfdb6c2db,0xdb40e15132e14db4,0x3e105501e1200248,0x1133e1313131315b,0x370f83343132e133,0x590df3323e42df32,0xfcdbfc0e143383e1,0xdfdb33590dffcdb,0xdbfc303db11fc59,0xfbfc33fb3e1db0db,0x33fbfcdbdb3efc11,0xf3fc370f6c3117fc,0xe3f42df33db3fc70,0xc1052df70f590df0,0xc13171db1fc170ff,0xf3370ffbfcdbdbf,0x9b4115b15b3e1fc7,0x5bf0409b40b40b4,0x15b0e100cbcb00cb,0x1005b05b0e02e15b,0x1e03e41e11e004fe,0xc24e07e15e0401e1,0x202040403b023b3,0x42421e0404003b3b,0x1e04242512df02e2,0x3b4e0442020e0202,0xb00b07b03b0e09c0,0xe020e04b0e07b00,0xa05b05b2e03b03b,0x12df2e01e242420e,0x24bb2021e042425,0xe1df442d0df441e,0xb40b70b73b40dfe0,0x7279b40b70b79b43,0x73b73b73727cb7cb,0x49b717a75b45b41e,0x7747747472e4149b,0x77477474747472e4,0xe74482e7dc4db2e4,0x3b2624db482e7444,0x1e464261e21e41e2,0xf42e240e243e21e6,0xf0e2c52df0e2852d,0x44e2a52dfee2952d,0x221e4daf2e24227e,0xb60b67b4223b63b6,0x62e23b63b6227b40,0xe65b5b645b4cd2b6,0x3e24242062b0e600,0x6262624242662266,0x41b441b644664424,0x62266221b41b41b4,0xb52df2b0e626291e,0x62b0e69b0df460e4,0x266242b42b662b0e,0x552df2b266241b64,0x4262b62b69b0df44,0xf2d52df24242e242,0x9b0df44241b2622d,0xfa1fa84841e1df44,0xb2424a4abb2bb2a1,0xe43b72df0e431e2c,0x4343443463232e20,0x40e240e28c0df0e2,0x2852df61e2cd64e2,0x2062df0e2262df0e,0x2e25e44e2162dfee,0x2462df1e654f2e26,0x41e23d2362df2a0f,0x41e62d8f25c1e21e,0x620e01e24242e21e,0xf002062df42952df,0x40e2362df5e2462d,0xe465c1e242621e,0x7b0090df21e09c1e,0xe04b0e07b00b00b0,0x5b2e03b03b0e020,0xe01e242420e0a05b,0x241b20022e042421,0xe1df44211df441e0,0x9b40ace02be08002,0x33443348b49b48b4,0x41e31e47b37b3ee4,0x72e47b47b0e40e37,0x3443343341e370e4,0x3434437373434344,0x332e41e73e437374,0x3348b49b48b49b44,0x37b30e47b47b3ee4,0x2df334343434341e,0xe41b41e3443344f6,0x447b47b0e490e470,0xa3a43434437370e3,0x4e47eb7fc0df1e43,0xb48b49bde4334433,0x4343434341e38b49,0x77b3447b34433433,0x1b43a3a434344373,0xb7d62df1e4334433,0xe47b6e472e4947e,0xb20b27b1e20e37b,0xd422290df62e27b2,0xfe200e2203df202c,0xe4641e243e2be406,31727201]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 32 [0xc14097032614f0e7,0x97032da140970322,0x2861409802196140,0x98aa03261409803,0x326140987032614,0x970300d6140977a,0x80d6109703280d14,0x46b7703261097032,0x5d7032616b603261,0x3261474d70326143,0x4e1d703261401e70,0x32514e1d8021961,0x1e7039c251e1d73b,0x3251421e70325141,0x149a803261469d70,0x326149a8d0d0326,0x149a703259149a77,0x703252a49a7032fb,0x51431e705c32549a,0x5d703251441e7032,3301708]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1946 [0xb00b0b007b0200,0x3b3b1e02007b7b0,0xdf400e52df0e03b,0xe01e21e05e20e0ab,0x20bfe03e41e01e23,0xb23b2e23b23b3b7e,0x2e72df08fe2a1e23,0x2a226227e1b1e64e,0x5e21ea7e64d1df2e,0xdf0e2a9e27d1e21b,0x6e2f72df08fe28c2,0x2297f64e27e1b1e6,0x46641ea7e6d8f22a,0x640e67b48b48b47b,0x64cd9663b43b3b0e,0x52df0e63b43b3b0e,0x1e406644e2df604b,0x464664a640e640e6,0x46464664182df646,0x46446441b1b41b1b,0x6caf5e6a4e61b41b,0x1b4e61ea0e4a6f2e,0x28f2dfbb60026696,0x62b660e3b6600626,0x621e606de2df0cda,0x2df0e6262482dfbb,0x262620e1b41b4628,0x6bbbb6a0e645fbb6,0x4240e26bb3e6a44a,0x52df622903df61e2,0x462df3e2262df42c,0x2682df2e20462df2,0x25e41e23d682df2e,0xf98f3e298f1e2426,0x4242e23e41e646d8,0x32d52df6203c01e2,0x62df862df202fb03,0x2626207f2e242427,0x3e47bf27bf2e2424,0x4b1df3e2c3f23262,0x2e21e41e6463b1df,0xbb6205d01e21b21b,0x4b202fb0311df4b2,0xe2782df1e2a62df,0xb41b41b1b1e24b4b,0x8f4b24b0e24b2621,0x45e244b40e4b3e6d,0x422290df62e240e2,0xe200e2903df202cd,0x462e44e2982df03f,0x47af2e242262e27e,0x2df7e21e41e61e46,0x45e2402fe235e235,0x5f2e242e262e2be,0xdf7e21e41e61e464,0x9e2411df4b5e2452,0x41b41b441b446464,0x60e24bbe24b6e21b,0x424244b44b3e6446,0x62982df6275f07f2,0x5f75f162df4a52df,0xf0362df2682df027,0xb2962df562df662d,0x43d0df446b464246,0xf2848484843e1df4,0x23d3d855f626e72d,0x6fc2f2782dff72df,0xf24b882df082df23,0x2df8e8f7b1df4b3b,0x6282df63d0df4418,0x48643f6382df638f,0x27b20e00e2484848,0xb3b207e27b20b20b,0xb1e2752df6223b03,0xc20030f4225b25b5,0x7e240e240e200229,0x20040e240e2621e0,0x40041e20022c82df,0x221e0200204404e,0x242420443e044064,0x2652df60d82df02e,0xdf0f52df42bb0df4,0x4bb004244b202c82,0x4804e1df44bb0df4,0xdfbb024b1e060020,0x843e0bb0df40b82,0xe07b20b20b27b6e2,0xb23e0623b03b0220,0xf202e2008e200224,0x1b60061e2022e82d,0xe062002201b1b03e,0xaa3e06606600222,0xe27b20b20b27b1e2,0x223b23b3e23b23b0,0x5b25b5b1e2290df6,0xe2303df20230f422,0xf2e24226de242200,0xe243e2be44e2f82d,0xb0e21e41e61e4641,0x20b20b27b0e23b23,0xdf6223b23b4e27b,0xe2bb202cda2229,0x64e27e1b1e608fe2,0xba2ba7e6bb2e2a22,0x7b48b48b47b46642,0xf0e691e63b43b664,0xe406645e2df604d0,0x464640e6490e6462,0x6449949946464646,0x1e90e4de69494644,0x2b1e9002e9db91e6,0x7171252dfdb90550,0x41499727292b9494,0x196e19941412b2b1,0x741e1711152df82e,0x19492e494741e164,0x697442b69767a61e,0xb42b787800fe1767,0xb99b91957371942,0xe0cb0cb0e09b90b9,0x797910505012e090,0x1e99e072b72b5e0,0x457371402fe02b6e,0xe09b40ba0ba9b41,0x3e03b03b2e0cb0cb,0x45e01e4105b05b01,0x6fe0a6e01e49e01e,0xe07b00b00b07b020,0xe05bf21e0023df21,0xe05e20e0405b05b3,0x3e41e01e21e02e22,0x24262e242420dfe0,0xb0e20021e01e2024,0x6461e2003e403b23,0x4200221e43b63b0e,0x1e0270424232e242,0xe40e0202422000e2,0xb63b646bb73e2003,0xe270e20e0221e43,0xe270e23221e01e27,0xe03e20052520070,0x61e202203e20e02,0x201bdb0a1b6b1b60,0x3e0606022073e200,0xb20b20b0e21e0adb,0xe261e20b20b0e21,0x200525200a28b28b,0x2202203e20e0205e,0xa6b98dc966006600,0x22083e200209db0,0x47b1e40adb3e0606,0xb30b3447b40b40b,0x2e47b47b0e40e374,0x334474e343470e47,0x37ce433434343434,0x71e4373743434437,0xe00b00b3e01e41e,0xdc84a47b47b4a408,0xe4800fe08dc0b40b,0xfe082e086e084dc2,0x30b33b75e04a4a02,0xb70b70b79b73b70b,0x970e327cb3cb3279,0x17575710e75b75b7,0x37373373372e3737,0x7375e92e73373737,0xb5e7373773732b73,0x9b73b750e33b71e2,0xb3cb3279b70b70b7,0x75b75b7070e327c,0x372e373717575717,0x7337373737373373,0x73732b737375e92e,0xe03b01e2b5e73737,0xb00b07b03b02b0,0xb02b3e04b0e0207b,0x76003b03b2e05b05,0xe076762b2e01e676,0xb92b2b91e0692b61,0x5fe02b6e02b2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 32 [0x1461e703251451e7,0x703252a4f1d70325,0xd141a8032f0d141a,0x259141a741d032f0,0x1a8703259141a803,0x25911a73b0219514,0xa709c219511a7703,0xa28511a870219511,0x1a870328511a8033,0x3a2511a770325b51,0x50d703251471e703,0x3251450d80219514,0x4f9770325150d770,0x7032614f98021961,0x14f977a032614f98,0x980325914f977326,0x5914f9770325914f,0xf97032fb14f97732,0x3259b1f9803252a4,0x91f97703261f9770,0x7035a251f9870325]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1835 [0xb79b43b457373b4,0x27cb7cb7279b40b7,0x45b407373b73b0e7,0xe4175b75b414075b,0x7472e47747747472,0x784db2e474747474,0xa4a2e7444e74482e,0xb49b4115b15b0e14,0xb0cbcb1e09b40b40,0x5b1e141312df040c,0x1005b05b0e0115b1,0x1e01e41e11e006fe,0x1e05e1415e0401e1,0xb47b0e47b37b344,0x740b30b3447b40b4,0x472e47b47b0e40e3,0x43343342e343470e,0x7ce4334343434434,0x3e43737434344373,0x1b0e26b3e21e41e7,0x250e2a2260e268e2,0x6d3e2ade2c42df25,0xbdbdb6b1ea1e64e2,0xe21ea7e61e2a6e26,0xe2a26262e26b26b0,0xe2c42dfdb2db551,0x1e26ddb2e2db0e2a,0x6bddb2a26bdbdb6b,0x21b0e26b5e23ea3e,0x2322620202e202e,0x23d3e2ade2025252,0x6bdbdb6b1ea1e64e,0xe21ea7e61e2a6e2,0x32600220226b26b,0xe23232e42df32055,0x3232e23322323232,0x30e6bd32326b336b,0xea2b2b22833a63,0xeaeba1a1a00aa0e,0x2c1692df2c71841f,0x76768b7b8b7ba871,0x2b41fa41f2ba2baa,0x26b22b2b15b15b2b,0x262112df0e23d26b,0xdfdb0db2db020e36,0x666b2332f42dfd42,0xb8dbdb6b86b86b6b,0x6d3236d232328336,0x6492df83d3d33232,0x63376db641f66dcc,0xcccc3cc38ccdbdb8,0x61e12bbe1a6e10e2,0x772b1e1811e2b677,0xa61e1767682b82b8,0xa2b1e1a176768767,0x92df785e1d9fa2ba,0xfe1d80df6e17886,0x86b86b6776052df0,0x776b86b86b1e11d1,0x2df676761e176768,0xf810c1d80df76749,0x34f7692df785c841,0x1e1003e1bb9e148f,0x36361e2b01712b19,0x1e2b1e10e2bbb41f,0x12b2b12b1e12b0e1,0x41f100e174e15c0e,0x59f32325c41f8484,0x4481db41f41f665c,0x2b1c1cdb11db6e18,0x74710134e170e12b,0x130e7380df323284,0x2b71311db6e17448,0x3112b5e1d80df8e1,0xf332b1e1633602e1,0x15c2b41f2e2b180d,0xd80df0e3392df31e,0xe1363612f36312f6,0x1c3e135b2b5b31cb,0xb2b50e35ba2b1c2b,0x9b2b0ba0ba9b2b5,0x3b03b2e0cb0cb0e,0x3db32b10505013e,0x1e2bbe0332b33a5e,0xba775ba06fe0a6e0,0xe03b03b3b6e01ea5,0x78781e0a03b03b2,0x801eabe037a37a1e,0x55311db8e0a03fe0,0x112e04db841db53,0x535b535b1415510e,0xdb5e03db3db11db5,0x40e0803000e3db33,0x33a3aae0a3008833,0x1be08db8db308c34,0x5e070fdb331db1e0,0xf2e0833fb1e01e8,0xf806fe0892df6e07,0x80070ffc33992d,0xe07b08b08b07b06,0xe090e080e060e06,0x646462e42e03b03b,0x6b464642e062e064,0x601fe0406b6b46b,0x2020404027e042e,0x2dfe32df0e04042e,0x42421e01e24242d3,0x1e40440442e0202,0xf8f9b1df3e20220e,0x6b020201e40448e0,0xe0a04b2e020201b0,0xb1e20e02b42df6c0,0x9e021e06b46b46b6,0x202020201e22e08,0x32dff32df0e2022e,0x41e20e02e2006e2c,0x20e020024335e400,0x306044064ab1df2e,0xe06b0e00e543340,0xe088e020e020e01b,0x251e27e01e20e0a0,0x1e6b1e01e2000e5,0x4e0525082e22e055,0xeb0eb0550550055,0xf5050eb0eb2e0202,0x532325e03232142d,0xb556b0550500500e,0x5005500500550326,0x202e58558055005,0xdf30e2022e020202,0xe02e2002003e2042,0x35531e6b60061e20,0x5306060e033e2002,0xb00b0e00e5355305,0xe0200b00b0e01b00,0xe05e20e0a08b08b8,0x6b6b9e00e5251e21,0x82e22e05500e6b8,0xb1e405500553e055,0x30b3447b40b40b47,0xe41c0e470e4a40b,0x2e34340e3447b47b,0x4b92df0e34343434,0x3443737ae4334334,0xb71c1e43eb36b434,0x131413131411e47e,0x20e30e411442df3,0x55350334341e120,0x6e0110e340535003,0xdf2e0f3f6e0e02df,0x1e0246b2542df642,0x4841e04bf44f3f44,0xf6c2fba92df28e08,0x200484800fe0bb1d,0x322df6e0012df6e0,0x2332742df505505,0xf21e05e586b86b1e,0x502e54af323a92d,0xb1eb1818801fe51e,0x2df8ebeb8222df8e,0xe8484a42df585342,0x58808020a92df820,0x45110e51c811c185,5587941]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 32 [0x1479d770325104d7,0xd7032614e4d70326,0x261473d770325189,0xe87a03261473d803,0x1b8d473b03251481,0x4703251d8d470326,0x85101d480326162d,0x4c47732514c47032,0x325191e4703252a,0x199d4703251a1e47,0x32195122d480326,0x1a7d470325122d47,0x4703261c8d470326,0x32610a47032610b,0x1c1e4703251b1e47,0x8703251b7d480325,0x92d147703251d1e4,0x3a0d592d14703d95,0xd14770325e1e1480,0x325e7d1480385a9,0x7325b9d1477]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 2049 [0x52e106e1511df6e1,0xe51e41e1246b2511,0xe5f3f824f3f21e15,0xe11e5a2e59e17,0xe07b00b00b07b02,0x2e03b03b0e020e02,0x3b03b0e0405b05b,0x1e23e01e23e05e20,0x7b1e20bfe03e41e0,0x3b6e2027b20b20b2,0x2425b25b202623b2,0x2401fe200e26cf20,0x43e2be44e2c92df2,0xe41e61e46462f2e2,0x152e1ac6e1ec6e11,0xc4ec443e1246b251,0xc21e10b550b3e54a,0x15e5be17e5ec824a,0x7b20b20b27b1e20e,0xe2623b23b2e202e2,0xe2a0f202425b25b0,0x44e2e92df02fe200,0xe464d5f2e243e2be,0x21b24b0e21e41e61,0xfb04b04b26002202,0x22fb22390df4b202,0xb44b44b4b1e24b4b,0x6d5f4b24b0e24b24,0xb9552244b40e4b3e,0xa00a9009a00a9dbe,0x4db1512e535db1e5,0x151451c85520e855,0x22a04fe255415158,0xb20b27b1e2933df,0x23b23b0e204e27b2,0x4b202025b25b0e26,0x6b6b1b1e61e200e2,0x3e26b1b6b1b6ba1b,0x930e58a8a7e61e23,0x331e52e3a2e378e3,0xcb3239b30b30b39b,0xe33b33b37323cb3,0x131e513035b35b30,0x85592b92b91e71e3,0x7552e73552e382e3,0x636363602b02b55a,0xb07b4e036363e03,0x2e04b0e0207b00b0,0x5b05b0a0e03b03b,0x62bbb6003b03b2e,0xf2b2b4d0df2b2b1e,0x45505fe0baf6e0dc,0x79557a7738bc4373,0x737311463b3b67dc,0x11073b3b71138bc,0x571c373784841551,0xe0107550e7a44a5,0xe01e3435e01e3001,0x2e01e31e45e0303f,0x3441e3439e032e04,0xe34347b30e47b47b,0xdf33434434434342,0xb40b47b43344a33,0xe4a40b30b3447b4,0xb47b0e4412df0e47,0x3737ce43340e3447,0x77c1e43a3a434344,0x5b2b335b2b3e47eb,0x2b332b5e032b3933,0xb2b0b2b9b91e033,0x5b2e0cb0cb0e09b9,0x105b05b013e05b0,0xfe02b6e02b92b95e,0x30b39b6e32bde306,0x323cb3cb3239b30b,0xb35b300e35b35b37,0x1e3135b35b313035,0x75e32b2e35e2b1e7,0x3b0203b0e01e2b5e,0xb1e06001e61e05e6,0xe060e07b00b00b07,0x5b2e03b03b0e020,0xb2b1e01e60e0a05b,0xfe06ae06b2b2b6b2,0x70031cf2c7373705,0x8b8b7b0077292df8,0xc757311703b3b07b,0x11703b3b011385f2,0x2e8011015b5b75b,0x86e08005a2df83e,0xe35d0df39e01e31e,0x9b30b30b39b33e01,0x3b03b2e0cb0cb0e0,0x10e0135b35b31300,0x5d0df6e01e87e010,0x2663b2663b202fe0,0x2662662262262626,0xb60b67b66262626,0x662e23b63b6227b6,0xe65b5b665b6a1f2b,0x1e62662062b0e600,0x1b91b91b1b91b1b9,0xb0e626270e622622,0x1e2b62b6e66a2df2,0x6262623621b32663,0x23624b3263236226,0x37b7b66362c33df3,0xb32627b30b0b660b,0xb23b366223b3b663,0xb5b665b3bda66223,0x66203d7f66306635,0x20e362627e1b1e62,0x6f0e04ba4ba8e626,0x1b26b20e020c6f0c,0x21e02f1f22672df2,0x7b3e0da2df00a28,0xe04b0e07b00b00b,0xb05b2e03b03b0e02,0xb1e021b1b20e0a05,0x7e1dfa1b611df81,0xaf34b21e0aee02ce,0xdf872df24b39af29,0xba8f24b2d72dfc72,0xf2bb31e0bb22bf24,0xf30069f34b24b369,0xb37b4b0016f2f33d,0xb32872df27b30b80,0x722e2f4bcb1df4b4,0x5b3a82b33b03b02b,0x200229c300a35b4b,0xf4b4bbb004b24b4b,0x4b808e1df4b4b69,0x2dfbb024b1e06002,0x84b3e069f4b00b,0x37370b03b00b03b,0xb79b71e0373736e,0xe0cb0cb0e09b70b7,0xe0775b75b797030,0xe02b6e01e97e0101,0xe40b03b00b03b03f,0xb79b41e01e45e01,0xe0cb0cb0e09b40b7,0x5b45b4a7003b03b2,0x45e09b010109b077,0x7010102fe086e01e,0x215511e7fb77fb7,0x9b49011084487820,0xbc870d7fb1173b17,0xf0e7fb770b70b9bc,0xfb780b70b70b3b2d,0x78b8cb0df1e790e7,0xe50440e010176b8b,0xe40112e051150500,0x40e509b505115501,0x50050556b5004455,0x211fe15545540550,0x241e54e43e122442,0xe506e45e12204042,0xb5524424421e1041,0x16b01fe145545e16,0x43e12244224e146e,0x223b43b42241e54e,0xe506e4113b13b0e1,0xb5524424421e1041,0x6b77010145545e16,0xbbcbc15151e76b77,0x46b711420026b771,0xe76b0b76b011084,0xbac7781e7ec1e71b,0x4fe13b113b3e176,0x15e90b990b996996,0x56e10b1510b10b3e,0x9692b60b960b9611,0x1e2b0e12b3e96969,0xe13131531e130e1,0x334ac4c110505313,0x3e1db4481e120028,0x33237b2df323ac9b,0x1e30e143381e1ec,0x4ce01e3436e01001,0xe03be00b330b331e,0x1e39e032e042]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 32 [0x59b147032599b147,0x470325f1e14703d9,0x3262c148032602e1,0x4772d03262c14870,0x5912e147032677d1,0x470321932d147032,0x232d146039c232d1,0x147033a28bc14803,0x33a2bc1470328bc,0x196da147032bc146,0xa14870326da14802,0xa326da1477a0326d,0xa14703c4d6da1477,0x32622e1477a032d,0x6b9147032618d147,0x14770326b9148032,0x3259b914803259b9,0x9148035a2b914770,0x7032b91467035a2b,0x232e61477032b914,3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 2064 [0x23232e22e3221b22,0x6672331e23232323,0xb1beb1b6b1b6b1b7,0xe3030373021e3226,0x3535300e36b0e3a0,0x323233236b232320,0xe18ebeb867676767,0xe1244201fe141143,0x45e1220404225e41,0x24421e104545406e,0x1e31e45e1727244,0xb39b33e01e36b3ae,0x1b6b1b5e00b39b30,0x3b2e0cb0cb4e06b,0xb0335b35b3a3003b,0xfe06b2e00b010100,0x3e2002020e01e202,0xb00b07b2e01e21e0,0x1e01e20b07b07b00,0xe023e01b1b91b1b9,0xfe060f2b00190df0,0x280e2e72df3e20a,0x6b96b6b246b20e02,0xe202fb1e062006b9,0xf6d1df1e2503df31,0x1df3e20020025d1d,0xa4ba3b63b0e6bbdb,0xb91e1b21b1bce24b,0x20e0faf62001b91,0x3b220020021e01e2,0x2b2b3b63b2e603b2,0x20962b62203b4b3b,0x6bb66972df62b2e0,0xb07b2e02b64b61e0,0x91e0691b60b07b00,0xe03b2e02b4b92b4b,0xb05b03b1e03b04b0,0xb4e03b03b0e03b05,0xe21e05e205fe04,0x70e202202e20020e,0x1b01e1b60063e272,0x70e270e23221e01b,0x4e20e020e0525200,0x760aa3e060602207,0x73e637263722e676,0x891b967767676766,0x9a9a99a6689a91b9,0x3b3e637263726898,0x6aa976763b76673b,0x64faa9eb2dfaa90e,0xe31ea696966a9a66,0x1b37667ae3a6e378,0xebeb6ba2c2ca82e3,0x22e376e383cb4e38,0xe322fa3367676767,0xaeba3380e380e321,0x32323232e232322c,0x1b1b661b23323232,0xb2323281b81ba1b8,0x2f6a6a32323b3233,0x62e0ccacca622f62,0x741f00b12df072e0,0x8d1df7790bcbc0e0,0x79b2df3b00700630,0xf74e0bc0bc0260e0,0x6761e07bb7a2e052,0x6612df4e02034e07,0xb080e067761e0767,0x2034e0a9bb93e01,0xd1df7678bf6bbf4e,0x300fe0a0e0cc7e01,0xf30e03300730e04e,0x1e30033001e3392d,0x1df6b82e31b37007,0x30030ebeb01c6b71,0x301e3bb2df3cb0e0,0x2e07070033007303,0x20e30033cc0e3a3,0x2002232320ebeb0e,0xb233202303232300,0x1b80a1b81b1b001,0x1df323cb2df23002,0xacc3e0a0a02302d,0xe07e6006060e01e6,0x7b07b08b08b07b6,0x1b03e1b61b1e68b,0x9003b03b3b1e067e,0xe03b03b3b1e060f,0x9e0a3e0606be015f,0x80e2f72df220e022,0x1d04ac06b1e0200,0x206b1b6b1b0e6b2,0xa0df8026f0e03c0e,0xbc1dfcc1df0e03,0xb1df0c1df3e20e02,0x220204ba4ba5e0f,0xdf01b01e202201e2,0xb21b1b204b01b980,0x201e1b01b1b01b1,0xb0df4b0bb0e05d0e,0x24e0ec1df4b0e0d,0x202e23e04b4bde02,0x201e206e2002e202,0x2000e27e1b60061e,0x4b22db0df4b0e200,0x60663e02002dc1df,0x1e2004b4b060606,0x1e21e03e2002020e,0xf01b0033df01b4e0,0xe1b1e021b1e200a9,0xa00190df0e023e03,0x26b201fe028e060f,0xb221e0a24b25e01b,0xf4b1b7e0532df224,0x1e09e1df4b1b811d,0xf5e04b1b1b4b1b1b,0xccf0d1df2e0db0d,0x20e02e26e0a00fe,0xb2e01e21e03e2002,0x21b1e20b07b00b07,0x3b1e023e03e1b1e0,0xfa00190df0e03b0,0xfe025e03b03b0e06,0xb27b07fe202e206,0x41e20b27b27b20b2,0x1b41b441b4464642,0xa22623b23b3e21b4,0x200e2e3f202eb0df,0x4660e29c2df22a3e,0x3fe208e24a4a3e64,0xb0e20b27b20b27b0,0x4e27e1b1e6221b21,0xa22e9f6223b23b3b,0xe200e2a0f20279f,0xd2df0e2a2260e26,0x3d221ea7e646f0e2,0xf1e2082df2202022,0xf2132df0e282302d,0xb26b6b2246b2132d,0xc01e26b1b6b1b6b6,0x2fb0332d71df6203,0xfb23262624be2f20,0x1e21d2df325a1df2,0xa8a3e61c1df2c1df,0x21b21b05fe20ae28,0x7e1b1e6221b21b2e,0x2268f622023c04e2,0xe260e2025252023,0x7d0e263fa1e2a226,0x23d221ea7e67d0e2,0xf02df1e27d220202,0x3226b6b23230e232,0x1e26b331b6b6b23,0xf320550328af6207,0x32323322323232e2,0x22833a6330e67d32,0xa81ea2a8a26ea1e8,0xa1ba8a1b6ea1e80e,0xeacb6ea1e80ea81e,0xddea60ea64eaf9f0,0x2880ea6daacca2a6,0x8338d12df83236d8,0x86bfb8fb0e8f12df,0x1ffb80e30336e86b,0x3a1ca1c1c861c680,0x88fbcccc8cc2fb83,0x21b26b20e8a3a6d3,0x17f27d2a2826262e,0xd81b1b661b21b1b2,0x281b81bae1dfa1b6,0x3faa71df622d2df6,0xfa46f2fc2df279f6,0xf6cc2df66da6ac2d,0xdf23232ccacca6f4,0x232329f1df0e2082,0x22a92df226d3236d,0x2232df17f3232df3,0x6d86b6b666b26b6b,0x6b86b86bbe1df86b,0x3d2df62881b3831b,0xdf2fb20e3b71df62,0xe2f1c1df2c1df5a1,0xf66dcc6bc2df8e2f,0x63ec2df76fb6dc2d,0xc3a8cc8cc866c1f3,0x90df00fe2cccca3c,0x2245e24b9e200e20,0x464640b27b20b27b,0x6e24b44b44b444b4,0x623b23b3e24b224b,0xcb225b25b5b22cb2,0x6446600e24b202cb,0x44b44b3e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := decS stop_W 32 [0x2e614703287d6147,0x4703252e61470324,0x205d614703262e61,0x614703282d614703,0x3282e614703272e,0x2e614703292e6147,0x47032b2e6147032a,0x980d6147032c2e61,0x47703280d6148021,0x2196147021944d61,0x614770219614709c,0x3b021961477a0219,0x286148033a286148,0x14703248d6147703,0x4703d96146032d96,0x325b61480325b61,0x2614703268d61477,0x460313d26147033a,0x40d032614704a261,0xd2e0326147]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 2682 [0x4b66a72df61b64b6,0xb61e0d02df2e0206,0x4b1b1b4b61e04b64,0x1e00b07b00b07b06,0xb2e04b4b1b4b4b1b,0xcb0e03b03b01fe04,0xb03b0e0cb05b05b0,0x4e02060e07e6de03,0xb07b01e61e02e6,0x1b1e00b07b07b00b,0x66e03b0203b4e03e,0x190df0e03b03b4e0,0x50fa005b05b5b1e0,0x23b63e2424203fe0,0x6242426226223b62,0x67b40b67b4246262,0xb42b442b4464640b,0x62663b2663b22b42,0x3b60e2626291e626,0x2b0e6063b65b45b4,0x2b1e62b0e6446606,0x22622622626242b4,0x626262623b6223b6,0xb60b67b626626262,0xb1b4b4b1b1e60b67,0x620e64b1b4b1b4b4,0xe64b626624b1e626,0xb65b6cb6223b23b0,0xe606a5f0e606cb65,0xc0e01e242421e4b7,0x2021e042423e0209,0xb07b00b07b0244b,0xe1df44911df441e0,0x3e04b8e0204b4e0c,0xa05b05b2e03b03b,0x224b224b24b201fe,0xf4b224b4b22cf1df,0xf04b24b26002390d,0x7b4b24b4b202ad2d,0x4b0b4b7b4b0b4b,0xbb21e04b4b04e4b,0x2b4b0024b2e04b60,0x5b4bcb0e4b3b03b0,0x224b4b00cb05b0,0x4b4b3e04b4b0bb4b,0x3fe23b0e23b8e20,0xb91e60b27b20b27b,0xb22b92b92b4b92b4,0xb263e277e23b0e23,0x3df2023b25b25b23,0xb2b4b2b7e600e240,0x7b6e2a2e2602fe24,0x2b1b1e60b27b20b2,0x6b1b6b1b6b2b1b6b,0x238e23b0e23b23b2,0x25b23b2623b23b4e,0xe2503df2023b25b,0x23b8e22ba2ba7e60,0xb27b22402fe23b0e,0x44b4464640b27b20,0x72265e24b44b44b4,0xb2623b23b3e24b22,0x24b202cb25b25b2c,0x44b44b3e6446600e,0x1e23e02020e07e2,0xb00b07b01e20e020,0xb4b6b4b4b1e00b07,0x3e028e02024e06b4,0xa05b05b2e03b03b,0xa3e20020e09e2ee,0x7b20b27b2e200220,0xa1b6b6b1b60060b2,0x5e27d0e201b6b06b,0xb03b0220221e0200,0x200a25b25b0e2623,0xa83e06606600229c,0x202202e20001fe20,0x40b27b20b27b2e,0x1e044b04b444b446,0xb02200222e021e02,0x5b05b2cb2623b03,0x6406600224b200cb,0xb67b0dfe604b43e0,0xa1b6bbb1b8b67b68,0x6b1b6b1b1e64b6bb,0xb0e6bb63b8e635e6,0xbb600e63b63b0e63,0xe6bbabba64b600e6,0x23230e23275f3e21,0x30e26b3346b6b233,0x2023230024b33e2,0x1e24b31e200e232,0x1e922433a6330e60,0xe9899006080e01ea,0x8b08b07b01e95e00,0xe0903e98b07b07b0,0x93e098e03b0603b8,0x66e090091e0fd0e0,0x9766966a0e6a6767,0xbb6767699790e696,0xb998668989989969,0xa689898b87b78b77,0x3b83b68668663768,0x690df8bbbb3b6bb7,0xc890e61c89bb6bb6,0x5b73b65b787f2c92,0x88e2df70869693b6,0xe6182df67676078,0x6060067676402df,0xec86b66b6b62e066,0x6b3c001d6bec86b,0xb87b78b77b6b06b8,0xaf603c060e09c868,0xbc2df66066e2df0e,0xb3c1df66bb7ac2df,0xc0c1c4c1df5c1dfb,0xe2df798087e2df00,0xb0971e073f57f978,0xe61b66b1e63b0973,0x66e2df06006a6bb2,0x632dfbb66bb4b660,0xa1b20fbb1b61b1b6,0x1b801b4b004b1bbb,0xb4b7b1b8b4b7b1b0,0xb604b060e04b4b68,0xbb00e4b2e0660604,0xb3e03b0bb4b3ba0a,0x890e63b094b3b09b,0x992c2c9abbbba98,0xdf2c68087e2df090,0x932dfa32df62c8e2,0x939f9939f99a9bb9,0xc7b9098095d006bf,0xe05da98b87b98b2,0xba0abb05cf905d09,0xadad9003b0bbbb3,0x5b9090093e09909,0xbbbb0e93b05b93b,0xb2b002b02b2e060e,0xe2b92b902b2b0e02,0xb8bf9b2df606bb00,0xb02b0262e00ebb6b,0x3b2b2b03b03b0e02,0x2df3b003b1e2b3e0,0x12df00230502df28,0x481e060059f59f7,0x9fc901a0df29f59f,0xdf661e02af2df0fc,0x1dfbb6bbcc2dfdc2,0x660e08040e0bb6c,0xc03b2bfb03b03b4e,0x3e26262602ba2ba1,0x6262660602662266,0xb60b67b626620260,0x1b91b1b960060b67,0x3b6223b1e091b01b,0xe20261e0620022,0x63b0665b5b665b2e,0xdd2df2b663b04b0e,0xb2b002b060060660,0x223b0e01e2424202,0x4242662060223b6,0x7b40b67b42462026,0x2b442b64060440b6,0x6226622042b02b44,0x20261e0662060226,0x645b4cd2df2b660e,0xb02b0e63b0665b5b,0xf46440ed2df2b663,0x40602b0602b060d2,0x2426262e2424202b,0xbb2a22df21f2df24,0xcf44d2f442b46424,0xf10fbb62628484b,0x44bd2df2bbb2bb21,0x76484862b62b6d2f,0x6003b03c73b2e676,0x6067076762b603c0,0xb97b70b77b9692b,0xb02b2b92b2b99009,0x64b9264b726092,0x2b92b2b706bb1e06,0x63c73b02b75b95b7,0xb03c0e0990993b02,0x327382df02b2b002,0xe06067380df3300,0x79fe1df380df8474,0x7600a4f272bc0df7,0x4833bb7bb67ec2df,0xfb0e73b0e027074,0xe62b771c02b373c3,0x9f2df2b22e6962b0,0x4b62b605d062b926,0x691b6064f2df02b6,0x90090b97b90b97b9,0x6092b02b4b92b4b9,0x4b06003b04b4b3b,0x94b4b9064b1e04b6,0xb3b03b05b05b4b3b,0xe0990993b0265d2,0x363602b4b002b05d,0xb6602df363482df6,0x36312f60e02b3002,0xb62bbb600630012f,0xf7b30b37b2b2b002,0xb2b12f2b2b0b180d,0x602b180df00f1df2,0x3cb2dfbb2df26600,0xe0ebfe7f4bbb234b,0xb02b33b02b706bb1,0xa1c2e03c2b03c2b3,0x69c33b0a35b2b5b3,0x1b64b601c2b03b02,0x5d06df1df664b66,0x2df4b264b4b26bb6,0x6af2df04b64b6c1,0x7b1b1b001b61b1b6,0x4b1b0b4b7b1b0b4b,0xb601b4b04b4b1b4b,0x4b0064b5e04b6002,0xbb4b3b04b4b3b02b,0x4b0bb05d0e04b4b0,0xb3b0cb05b05b4bcb,0x4204b4b03b0264b4,0x2df242426262e242,0x464246b2b22df2cf,0x8f40b133df0b446b,0xcb42626284840b41,0xfa0bf2df2df2cba2,0x6be2df60cf44cd2d,0x2df242424a4a62cf,0xf26262702df0e258,0xfb224a0df4244a0d,0x206c229cfb226c22,0x4a0df44bb464244b,0xb87b484841f1df44,0x6cf4b62620b87b40,0x4b4b24b4b1bf26cf,0x224b4b1bf029a1df,0xdfbbe2f7c1df4b4b,0x6bbbb64a0df441e2,0x2bbb3b62bbb6bbbb,0xb4a85b40848483b6,0x6602e6006e60e25,0x3e1b6004e620e626,0x67b60b67b601b1b0,0xe0600e61e060060b,0x600660663b6263b0,0xb03b0263b0660600,0x65b65b0e65b3e0a4,1611]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := decS stop_W 32 [0x326147ca0326147,0x6147aa0326147d3d,0x7a70326148d0d032,0x26147a1d70326148,0x7a1d032614772d03,0x12d147030c212d14,0x603212d1460e2d32,0x32f0d147032f0d14,0x7032e2e5914741d0,0x1959148032195914,0x1480328591477032,0x325b591477032859,0x59148030c2591470,0x35a2591477030c2,0x591477035a259148,0xc9d03259147ab032,0x32ec147032ec146,0x81d14703281d1467,0x1470328fb1477032,0x7032f2e1477032fb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 2498 [0xa2826262e21b26b2,0xdfc22df2703dffb2,0x732df224bfb02e22,0xb661b21b1b2390df,0xf1dfa1b6d0df81b1,0x1b0b87b1b81b81b2,0xe3fe3fa62620b87b,0x24bfb22d6f22fb22,0xdfa62e2dfa0d6f2,0xdf66fb66ce2df66d,0xa3b62bfb3b62bfe2,0xcaa5bccaaccaacca,0x602e6006e60e25bc,0xe63b6263b0e0600e,0x6b2b2b6b2b2b6002,0x67b60b67b602b6b0,0x600e61e06606060b,0xf6006601e620e626,0xb011f1e60600ee2d,0x6a601c2b063b0263,0x5b65b0e65b6bf2df,0x426262e2424262b6,0xb22d22df22fb2242,0x241b20d22df229cf,0xdf447d0df441b464,0x40b87b48848843f1,0xa0fa0fa62620b87b,0xdffcf22fb8c2df22,0x4bfb7dfc2df22aa1,0xe2dfaaa1df0fcf22,0xb6de2df67d0df444,0x2bfb3b62b3f2df6f,0xaa5b4aa4aa4aa3b6,0x26002e24241e25b4,0x9c73b2022720424,0x442b00424bb2003b,0xb4048019f44790df,0xe060020b87b40b77,0x4bbb224b72202bb1,0x2b002b003c403c2b,0x8403b02b73b02b70,0xdf0e25b4a75b4a80,0x202fbfba02df782,0xffb323e92dffb20e,0x81b81b884c4c832d,0x2dffb20202008484,0x2df004bfb4b24b0d,0x4f2df0bb0bbfb6e,0x200484ba4ba880fb,0xe24b4b3a0ffbfb1e,0xe32fb23fb3882df3,0x48334b4c4c832df2,0x34b21d2df3233833,0x76330e7e2f3e2f4b,0xb6e240384b338030,0xa22b26002e21b26,0x2503dffb22022fb2,0x1b1b2332df432df2,0xa11df2b1b1b001b2,0x801b8805f1df2b1b,0x20b87b1b0b87b1b,0x22bb21e0faf605d,0x5d2b003b04bbb3b2,0x2b02b002b005d2b0,0x2ba03b04b2b3b02b,0x5b03b05b2b3ba0aa,0x324b0e24b23231e2,0xf332324b3234b232,0x664b24b4b24b390d,0xb4b7b30b37b9e4b,0xf1e4b24b20e36262,0xb6bb64b4b6bb4be2,0x4b3b64b33b32b76b,0xe25b4bcb35b3cb2e,0x1ea002038e01e80,0x233df084e01ea1e,0x38e01ea0076f01b,0xa1e0a04fe03ea002,0x3a330030e04e32e0,0x70071e300332e01e,0xebeb082e31b3a88a,0xcb0e01e38330030,0x3e03300730707033,0xe30e0aeb022e3a3,0x2300200223232002,0xb001b23320230323,0x300201b80a1b81b1,0xa0a023079f3237d2,0x2e21b26b20acc3e0,0x2032df552a282626,0x1b81b1b661b21b1b,0xa2a7d262628551ba,0x3df6a6aa0f55279f,0xeb2eb2cc55a65511,0x2e525a2eb26262e2,0xb26b6b2032df2e52,0x51b2e5a6b8a6b666,0x56da2a6d2626282e,0xf2e56a6acb5a0f2e,0xe5a2e5a562e5213d,0x2333e232320e5cc2,0x2323232323232330,0x5e1b76672e23321b,0x3233231b232320e3,0xe31b0e303037332,0x676703535300e31b,0x6676768a8a6767,0x670e600637263726,0x8a1b1b6776067076,0x1b1ba0081baa1b1b,0x726372601b80a1ba,0x667ac2dfa0e60063,0x5a5a2e00ea0670a7,0x32070aa4e00ea1e0,0xe060676492df8632,0x328771b7886b86b0,0x83b0076bc2df8632,0x557557a7a0550e07,0xa7a070708703af78,0x34e07670e66d7877,0x507676812df4e020,0x3e01b080e0677605,0x1e0550a1b8d0df1b,0x7cc2df6b8f4e0203,0xc0e00e505504cf76,0xe00e5054e0a0e0c,0x50741f700231e055,0x551b050bcbc0500e,0xdc2df7002308f1df,0xbc0bc0553b50507,0xa5003e5000e56505,0xe3636558d0df55,0x363303061e033260,0x2e71b76336055036,0x1c6bb11df6b70078,0x303061e033260550,0x505507363ec2df63,0x1e50077cc0e7a70e,0x8055001e50070700,0x5501ea002038e01e,0xb0333df084e01ea0,0x5e05501ea0090f01,0x55be05503ea00203,0x34e00e5a50e00e50,0xf080500e50880e02,0x55850090f06b433d,0x55053e0508802308,0x55a00e5cc5050550,0x32a37372e3838558,0xa355833a33a032a3,0xa1ba8a1baa77aa33,0x2a373785580ea81e,0x33aacba032a337da,0xa07aa355af9fa33a,0xe5755a7aa7aa07a,0x8233a1e5a0a1e50a,0x530e52e38030233d,0x37d828551e86b86b,0x707077d52e380302,0x85e5cc583e57550e,0xeb1b1bdbeb1b55,0xe5ebdbebdbeb00db,0xb0090f2e1b32e522,0x3e51b5881b881b81,0x881b881b1b001b50,0xf532e5f90df522e5,0x513df2e50808c11d,0x30e582e5a2e502e5,0x86b1e71e3532e5de,0x51e382e3582e586b,0x72e51e7d11df532e,0x20e582e5a2e502e5,0x55232323232e2323,0x1b81b1b661b23323,0x3237d232328551ba,0x613df6a6a355279f,0xe2323232cc55a655,0x52533236d2323230,0xb86b76672332533e,0x2323282e51b2e586,0x2e59c522e533237d,0x62e572e56767cb53,0x32320e5cc2e5a2e5,0x550323230020022,0x502b92b990092332,0xf3234d2df2300205,0x50055009090550fb,0x30020e0232323205,0x2503e52533237cf2,0x2e586b86b7007233,0x35d2df2300282e59,0xb502e59c522e5332,0x2e502e572e50707c,0xe696dc60e52b2e5a,0xdf4e020e13df0e01,0x5b13df50a61c6912,0xc93e00b01b00b6e0,0xb1e0550a40f98dd,0xda6a40f61e00b020,0x8b08b0e00e505508,0x550e00e5054e0a0,0x2ec0e2ec2eb2eb2,0xe525aceb2ebac260,0xe11df6b006b2503,0x58ac6bec86bec6b0,0x60020b0e50b51b2e,0xdf522e5ec828ac2,0xc080b50b0e50b5f9,0xd13df2e5b13df50c,0x8b0e58b5a2e502e5,0x23230e23232320e5,0x2533e5253323ac23,0x2e586b86b7667233,0xc232320b0e50b51b,0x50b59c522e53323a,0x572e56767cb50b0e,0x58b0e58b5a2e562e,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := decS stop_W 32 [0xd51473b3244d5147,0x32b3d514703d9b3,0x9d5148032d9d5147,0x803d91951477032d,0x951470365d219514,0x705a219514805a21,0x514842d032195148,0x32195148fc03219,0x83b703219514975d,0xd514783d03219514,0x703203e514703258,0x9d28514803d98514,0x4803c3d28514803e,0xd28514903e3d2851,0x354d285148033a54,0x51480355d2851480,0x35a285148034a28,0x851487035a285149,0x4b0328514834d032,0x8514841d03285148,0x8d3d0385147ab732,0x7032d1d514]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1855 [0x82c2c81e2b9e01e9,0x2bae02b6e05e9be0,0xcfe19e03cf5af00,0x44533df0e9446494,0x492e41e1419972f9,0x2b661e1092609269,0x41969699644bd2df,0x141e1095959091e1,0x4940cfe142b42b3e,0x9b99b40b90b99b46,0x269492e41e1410b9,0xf2b661e1cb926cb9,0x141969699644cd2d,0xe141e1095959091e,0x7192e797942b42b2,0x7872b72b1e707190,0x99b90b99b9977978,0xb729cb727e97790b,0x9797997972b91e7c,0x979091919090e70e,0x80101771e2b79797,0x2dc77984841e7877,0xe7891e7a0e78020,0xb77a1e785f780110,0x994460040cfe1782,0x1e417b117b19944,0x661e100260026049,0x11e090640ed2df2b,0x1e15b0e15b15b0e,0x15b15b0e10059590,0x1717db7db02b403e,0x8b7b0882c2c82c87,0xf2c03b03b2e08b7b,0xb3b5b7e02c00fd2d,0xe5b03b02c003b5,0x7a2e787810013b3b,0x875ba75ba1e737a3,0x7781ea80ea77a787,0xfa6a2e7a7a1e83ea,0x2ea7a7aa76a7ac2d,0xa5a5aa3b7573ba3b,0xea7a7a3b70ea3b7a,0x81e7877118133771,0x76bc2df86877870e,0x151789d0df1e7a0e,0x18718557557a5515,0x185e181785b781e7,0x8b7b8b7b1484843e,0x3b6860e2df868282,0xf2c0e52c80e143b6,0x2c55055708067f37,0x3b13b1141185f83f,0x15b5a0df5b05b080,0x97171772ba3db391,0xb939398b7b8b7b3e,0x3b63b677993e2df2,0x191dd55950e97799,0x9792b70dd0151550,0xb15b12b2b3b43b0e,0x8b7b1494949e1775,0x5e2df2b692928b7b,0x50e90e143b63b696,0xc05575500e95c559,0xe2b3b13b1e141105,0x2df7141f115b75b0,0x12ba02c559500a7e,0x692df2c73731e717,0xb8b7b7882c2c81e7,0x78e2df2c737378b7,0xe72c3b73b63ba767,0x2c7785f72c2c5580,0x5b3b73b3b5b3b5b7,0xfe186e1785b75b3b,0x2c9b4646b41e1802,0x2e41e1410b89b40b,0xe1cb826cb2c26848,0x86886449e2df8661,0x413b13b3b115b186,0x83b15b15b13b15b,0x82e141e102c5852c,0xb0e03b2e03737484,0x79b75e0373734e03,0xe01e91e00b79b70b,0x6e02b2e0cb0e0cb4,0x10e0775b75b79703,0x3b113b00fe1be010,0xe91e1004094e05e1,0x2e02b01e16e05501,0x12b0e040e0151055,0x11e97e105501158e,0x63b6969692b90701,0xb92b90b0e1992b3b,0x113b5913b13b0e12,0x49e13b113b1e2b19,0xb92b98da2b92b42b,0xf2b63b63b62b2a22,0x2b02b012b2b6ae2d,0xe42b2b3a75b4044,0xb113b13b0e1a2b2b,0x2bbc747405500e12,0x2b92b92b42b47171,0x71e2b3b63b67a72b,0x3b53b9772b442b37,0x3b553b100172bbc7,0xba09b2df7012b32b,0xb2ba91bcbc81010b,0x701012ba3832b772,0x3a31e2b92b91e2b7,0xe2b3ba3b63b8bfa6,0x1a15b2b01a102b01,0xb977a0e2b12f0e2b,0xa72b2b3b92b93ba3,0xb7e1a2b01100e72b,0x62b6bb62b92b91e2,0x3bbb3b63bfb2dfbc,0x3b0e11e2b1e10e2b,0xb12b1e13b52b13b1,0x484be13b113b7002,0xa26baa9a98dadc98,0x6be2dfa63b63b6a2,0xa75b4044bc0a015a,0x13b0e10ea0e4bca7,0x345505500e15113b,0x984847701011ca34,0xdfa63a3aa59fa9dc,0x55aa3ba3b63bcc2,0x4bca1a15b401a10a,0xa93ba3b9770ea40c,0x50110557557aa3b9,0x105ca0dc2df7015,0x2b1055fb11cbcbc1,0x7c110b40b49e10e5,0xb20b2dc550dc5fc,0xb8153b53b6567cfc,0x3b13b1154e1bc8b8,0x4112b55a51c3b551,0xbc4715175ebeb343,0xad0df3a3adc55984,0x57a44a553b53b6dd,0x15a3b53b971e5757,0x5c584bc49e155015,0x5c59f4c2bc2dc559,0xb53b53b113df5656,0x13b1154e1a44a153,0x11055a5a3b5513b,0x501a0df41feb040e,0xc90df0e040051151,0x1a0df500e596a0df,0x501e5b13df50550,0xe15115151c1102e5,0x92b95e03b113b06f,0xe2df2e01e102e52b,0x1e11e01e11e51e0e,0x100152e102e53c10,0x500e501c1ceb0313,0x1c1e0dc55984bc4,0x5101105505055a50,0x50811a5b2e511915,0x2b52b55a5a03e505,85]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := decS stop_W 32 [0x9d514703213e5147,0x4d032f9d5148032f,0xd5148032f3d51473,0x32d951484b032f3,0x5147030cd95147ab,0x7703d95147034ad9,0xe8d5146ab03d9514,0x514803285d514703,0x25b514841d03285d,0x7ab0325b5148035a,0x60d514803223e514,0x3260d5148030ad2,0x2514703e9d251477,0x70365d2514703c3d,0x4d2514803e3d2514,0x70354d25147033a5,0x3e251470333e2514,0x473b039c25148034,0xd3a251480355d251,0x7ab033a25148031a,0xad251470353e2514,48]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 2288 [0x74371437147472e4,0x494747552e49746b,0x447440b99b40b99b,0xb729cb7299552e49,0x5755997442b91e7c,0x3b92b95b45b4990e,0xe5974493b70b50b5,0x69960cfe14552b71,0x91e10b99b90b99b9,0x1cb926cb9269552e,0x151955699692b61e,0xb13b12b95b95b0e9,0x552b155e13b10b10,0xc7c110b40b49e12b,0xc0b20b2dc559dc5f,0xbc8b8b81595567cf,0x51e1513b0e10b0b1,0x2e4112b551c51c15,0x9cf7437143714747,0x9b494747552e4974,0x49447440b99b40b9,0x7cb729cb7299552e,0xe5755997442b91e,0x1e53b9195b45b419,0x52b71e5971e493b7,0x5e45544544343445,0x455755a443a3a455,0x475e5443b571e51e,0x590041e05545545,0x90b9b0b9b99b7151,0x92b8090072f040b,0x2b1e00b00b0500e5,0x7b7b955050556500,0xb50b0b19591e52b,0x19501e504091510b,0x4554552b1510e515,0x1e400108016e01e,0x80e02b42b43e0585,0xe40072f040633df0,0x1e0552e08be05501,0x505502b442b10901,0xefe1000e5450e00e,0x733df2e41e124420,0x21e14556e472f0e4,0x40f2df4220422042,0x50403fe185524422,0xd0df6e141e54041e,0x51153e1022df6e1b,0x4582e51e41e12002,0x201f2df21e182e5,0x13df522e525bd0df,0x8500fe110f502e53,0x2e40e142e582e5,0x51582e51e49400eb,0x94972f490048510e,0x9503e5454848448,0xdf522e5804086b09,0x2b44910f502e5c13,0xe582e510e51592e5,0xe1249202fe10e542,0x24d2f21e18552e41,0x1455a5e19552d2f9,0xb90b99b969960cfe,0x9269552e91e10b99,0x9692b61e1cb926cb,0x5b95b0e915195569,0xb155e13b2e13b179,0x55984bc49e12b552,0xdf380df4c2bc2dc,0x1595955213df5638,0x551e1513b3e1a44a,0xe3434112b55a5a1,0xdc9dc98474330101,0xdf1c637371c380df,0x9a75571c07060ec2,0x4747a3b715b47171,0x191c71717755a0e7,0x192e05501101e577,0xb90b9b0b9b99b315,0xb0500e5092b000,0x5055d13df5002b0b,0x1511e52b7b7b9550,0x557570b0b10b0b5,0xe3737552b552b151,0x37337333b7333b72,0x9b77337355737373,0x52e91e70b79b70b7,0x3737cb327cb32795,0x970e5355773732b7,0xb71e53b0e75b75b7,0x2b552b71e52e7973,0x2b2e9eb9393bc2e9,0xb00b0900e97972b,0x3c2dfbc939390bbc,0x1bc1e92b0b90b90b,0xeb00b79eb72b92b9,0xb2b9eb2b900b90b0,0x31310e05502b8b8,0x101500e50ac41feb,0xe00b50b50b959800,0xb50b513df500ac1,0x191551bc448550b5,0x50550811bc9b2e51,0x9bae1558b58b803e,0x93e169967e19b0e1,0x2b90bdc9b90bdc9b,0xe1dc9dc92b40f98d,0x940f6cb926cb9261,0xe13b0e196968d96,0x5b2b5b2badc5e13b,0xc3b10b10b13b1abc,0xb0e15bce12bbc2b1,0xb49b41e124427e15,0x5e40b49b49b40b40,0x422cb422cb4221e1,0xe1a2a2442247f2df,0x454048e13b0e13b0,0xb5e07db7db1e4045,0x7db7db371db571d,0xbdb0bdb9bf11df9e,0xcb8e082c2c80b89,0x5b6e0021df0cb0e,0x5b03b6e03b05b03b,0xe0105050103b05b0,0xee45b4145b41ce41,0xe75e40b49b40b49b,0x7a3e4cb424cb4241,0xb1e43b4543b4947a,0x4145b45b41472b72,0x37331e43b454543b,0x1e31c330301011c1,0x332b1c9580df931c,0x30bb2df1c31c12f8,0x1c9d0df1e3a33030,0x5b32b0e733717173,0x3a0e32b0e3011033,0x7372e3832bebeb38,0xb33a035b2b035ba3,0x772ba332b3838332,0xba9b2b0ba9b2b2b,0x82b82ba2b2b82b2b,0xacb3cb2dfa2a3737,0x3aa32b3aacbacb32,0x2b3b792b3b792b3a,0xa0e372b72b7a2b7a,0xbaa12f2ba0a1a1a0,0x3be01e3a3ce01e32,0xb92b90b39b30b39b,0xe0cb0db2df37e02,0xb0e03b8e080cb0cb,0xe0335b35b3a35e03,0x11e00cfe13e01010,0x40b89b40beb9b41e,0xe0cb0e01e11e01e,0x5b13b15b15e080cb,0xb15b15b13b6e13b1,0xb1e9aa3e05050e03,0x93eb3131eb1aebae,0xb2dfeba84eb489eb,0x936362c2c0eb0a0e,0xb2b00eb1410e9090,0x1055eb500eb02be,0x4141aa0031515531,0x67e15b0e15bae199,0xbbc9b2b1e162bbb,0xc2e2b0b180df9b2b,0xf0c2df261e15c2bb,0xdfcbbb26cbbb1c2d,0x12fa62b12f6cb121,0x3b0e13b0e1bb6bb6,0x13a5b2b5b2baa7e1,0x3e02ba2ba3b2e13b,0x91e02b2b39313191,0x92b000bbc0b90b0e,0xe00b00b00b8bc0e0,0xb0b31911013e02b1,0x8b8b2b9b930b0b10,0x10012b92b91e02b,0x3131eb100eb41f3e,0xb9b0b9beb9b003eb,0x280df580df0beb0,0xb00b00b8eb1e090,0xe0e13dfeb00180df,0xeb7b7b8101005052,0xb10b0b31eb10550,0x902beb2b1c31b30b,0x39b31e701fe376e3,0xb90b30b39b30b39b,0xdf322e389eb92b92,0xa3cb3cb323cb32c2,0x35e73b3533b376e3,0x3b0e35b5b335b3a3,0x8e32ba2ba3b35353,0x31e79e3cd0df5e37,0x930b39b30b39b39b,0xf322e389eb92b92b,0x3cb3cb323cb34c2d,0xb33b30b6e3cd0df,0xe35b35b3a35e73b3,0xbeb2b83b353533b0,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := decS stop_W 30 [0xa251480378d25147,0x470388d251477034,0x2ad25148032ad251,0x8033ad25147d0d03,0x3251477033ad2514,0x47073e325147063e,0xc032514742d03251,0x2514783e0325147f,0x775d032514793e03,0x325147a3e032514,0x147c3e0325147b3e,0x74b32514783d0325,0xb2d47034aa0d5147,0x47032852a4770325,0x3252a474b03252a,0x254703263d6da477,0x5ce2d3254701c34a,0x5101d7705c325470,0x32610a67032]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1973 [0xb2b1e162ba60cfe1,0xba9ba9b2b0ba0ba9,0x552b2b6b2b2ba2b0,0x66cba26cba261e18,0xa556aa662bbf2dfa,0x5ba8e13b0e13b0e1,0x1812b1e5a5b2b1e5,0xe45150e141e1343e,0x2455451e40d44ec0,0x5a5242cf2df42020,0x54542e59e1acf585,0x40e50540e55b555b,0xe15bee145455a54,0x49b41e124427e15b,0xe14554e40b49b40b,0xdf422cb422cb4221,0xb0e1955244224ef2,0x41e55b4ae15b0e15,0x74747473e41e545b,0x747552e407140714,0x9b40ba9b42b474a4,0xb72a1e78552e40ba,0x755aa744aacb72ac,0x442b3b792b3b792b,0x15155ba0e57552b7,0x5454010141e5a5b4,0x7802028554848475,0xe575575717177557,0x395545e55b545110,0xb035b2b37372e32b,0x558332b332b035b2,0xb2b9b9977993393,0xb2b92b2b90b2b9b9,0xf2b22b37372b5592,0xb2bcb322bcb34d2d,0x9355a2b32b32b2bc,0x97997995b7995b79,0x2b15155b2b0e5755,0x10181332b1e52b5b,0x8484530e52e38030,0x205d2df8285590e,0x717bb5355a533803,0xa5a5110e57550e71,0x5a555b52b3b15115,0x1e45e01e4552b3e,0x79b2e4be03b0e03b,0xb4e086e00b79b40b,0x3b0e03b8e0cb0e0c,0x2e05b4575b4a71e0,0x35e01e35b010105b,0x39b31e2bce01e32b,0x3e02b6e00b39b30b,0xb0cb0e0cb0e03df3,0xb31e05b0e05b8e0c,0x105b2e05b3535b32,0x6e1221df6e15b010,0x1e1246b2be15a0df,0xb59b50b59b2e51e4,0xdf8245a0df21e10,0xe1cb0e5cb522e55a,0x55b502e53b0e13b8,0x372e3db390e15b0e,0xe51532e532b3a37,0xb92b997799339351,0x70b59b50b59b2e52,0xdf32b3d90dfa373,0xcb0e5cb52532e5d9,0xe53b592e5957979,0x5b5155b512e5a53b,0x5155b512e5de40e5,0x9b50b59b2e59e45b,0xcb522e53e41e70b5,0x55b592e51e4cb0e5,0x5155b512e5455b0e,0xb0e10b05fe10e55b,0xe51e41e1241b2110,0x21e10b59b50b59b2,0x13df522e5ec824ac,0xb8e1cb5cb0e5cb50,0xe55b5a2e53b0e13,0xe41e124920ffe15b,0x10b59b50b59b2e51,0x790df924790df21e,0xbae1cb0e5cb522e5,0x55b5a2e5a53b0e13,0x4747472e40e15b0e,0x353b0e53b2e51e47,0x9b2e51e474747474,0x744a2e70b59b50b5,0x447cb0e5cb522e57,0x53b0e53b572e5757,0xe10e55b0e55b5a2e,0xb2b6115b0e15b03f,0xb59b2e51e2b1e162,0x62b2b61e10b59b50,0xb5713df522e52b2b,0xe15b8e1cb5cb0e5c,0xe55b52b2e52b55b0,0x74747472e40e15b0,0x4353b0e53b2e51e4,0x59b2e51e47474747,0x4439f2e70b59b50b,0x47cb0e5cb522e577,0x50b53b50b2e57574,0xe55b0e55b5a2e53b,0x32e51e31b0dfce30,0x2e582c2c81e71e35,0xdf2e30b59b50b59b,0xf13df522e51e31b0,0xe51e7cb5cb0e5cb5,0xb2e53b55b53b55b2,0x1e55b53b55b53b53,0xe510e5151e34ce3,0x342e35e55e41e353,0x15e54ae51e47e51e,0xe124420dfe11e5cb,0x21df0e4833df2e43,0x23b4221e14556e43,0x4224803df4223b42,0x13b0e13b0e1a5524,0xe341e54041e504ae,0x1e3533e5351e3acc,0xe50b5ec2e51e81e7,0x532e51e3ac2e30b0,0xb50b0e50b5123df,0x5a2e572e572e51e7,0x8b58b0e58b5323df,0x3742b2e7dc72b0e5,0xa49f77d3f773741c,0x2ba77a71c71c72b7,0x2b0b2b8ddc0bdc8d,0x7ca2b2ba2b8d778d,0xb7aa0b7a2bdc7cdc,0x7a8d72b740fa1e70,0xb2ba2b71f02f2b7a,0x2b72b0e7a2b7b2b7,0x2ba7702f2bd3f0e7,0x43434342e34342ba,0xb3447b3443343343,0x47b40b47bde43347,0x3a3a43434437370b,0x3df1e40b3440b3a4,0x72e4c23df47eb7b2,0x3ec1e37b0e47b6e4,0x78e3b92df3e3acce,0xb3ec34eb44c2e474,0xdf8e3ac2e30b0e30,0x470b30b0e30b3823,0x34eb4872e3732e74,0x37b0e37b3e23df3a,0x7e2002020e03437b,0x7b1b0023e01e21e0,0xaf2e0033df2e0,0xe01b2e20e0f81dfa,0xe400fe03e1b6e025,0xa41eabe48b0e48b8,0x133df4a40b0e40b4,0xa7e4a2e4a41ea8e4,0xb4a0e48b49b3e41e,0xa88aa7e02e4a7e48,0xf83e088e03e80e0a,0xb00b0e00b0233d,0x7b8aa7b8aa0afe08,0xb80b87b81e08a8a,0xc8be07b2e07b07b8,0xe0ec0e8ec8ac0e8a,0xf7e0ec2e0ac7e081,0xb0e00b0333df433d,0x81e01e804fe00b00,0xec1e07bfba87b4ca,0xb87b4c0b87b4c0,0x3e513500e30ce380,0x1e81e71e32e5cb13,0x77e51e370f2e35e5,0xaf9af4b6e5aae51e,0xb4bd72dfc72df4b9,0xfbb00bb2bf9c1df4,0xff33df069f4b4b69,0xf4b4bbb002e4b016,0xb9af06f1df4b4b69,0x24f4b1e04b00bb04,0xe069f4b0e33dfbb0,6943923]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 734 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := decS stop_W 32 [0x9fa803251499d3e8,0x2514a9fa80325149,0x14fa8032514fa703,0x325148a8b870325,0x148b7032514798b8,0xd870325148b80325,0x1495d70325149995,0x325148aa5d80325,0x499498032514a5d7,0x325148a49803251,0x949803251421d498,0x51431d4980325143,0x9703251479498032,0x5142949703251794,0x4970325142949832,0x32511a4970325129,0x1449803251f94970,0x259b14498032592d,0x1449803261449703,0x328514498032195,0x51449803d9514497,12482]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 734) (nx := stop_x_8) (decHints stop_P 2965 [0x510e508f5159b0e5,0xf0553b53b3b1e505,0xb0e50b1df055ca1d,0xe5421df0e52b0e52,0x550b0b1e500e500,0xe5055050b50b0e50,0xe01e90e5058b58b0,0xe51e95e01e51e2b5,0x51e01e51e02b2e01,0x90e50551e12e502e,0x553b53b3b1e590e5,0xe5fa1df055aa1df0,0x100553e12b0e52b0,0x500e500e500e5015,0xe500e531f05500e,0x172e101017171e10,0xe51e90112e051517,0x101e51e02b001101,0x101012e51e15510,0x3b303390e390e301,0x131b72df0e33b03b,0x12b0e32b0e3182df,0x100e130e130e134e,0xdfe100e130e133e,0xe109901e91e13003,0x192e11e030302b31,0xb99b51e02b2b01e,0xcbcb3c03c59b90b5,0xf77a3df3c74f3cb5,0xb5b55b2bc1f53c84,0x31013131e11f3df2,0x19900901513132e1,0x11005502b92b991,0x905503c02b081fbb,0x5503c15131f0191,0xe50d0e5ec0e50055,0x7558a3df31e59c01,0x4e12f3df0e50c0e5,0xf2e133103131313b,0x500e511511331353,0x4cfb4cfb71173003,0xf30110d1f2e592e5,0xe592f532e5303082,0x551515517173c502,0x4f2e53c51e184f57,0x85510e50e12b2e59,0x7b558b58b8b557b5,0x1dfa1e550f01e57b,0x1dfa55a0e500e57b,0x55d4f31e52d0e5eb,0x30e580e580e516f8,0x5a55a0e570e5a0e5,0x1e59eaebdbebdb0e,0x51ea1e57ea1e59ea,0x7b38c0e300e35a6e,0x37b7b338b38b8b33,0xe3a92df2e330f2e,0x433f92dfa3373131,0xe3b4f81e356f84e3,0xb3f51e3a3370e378,0xe3a00fe3d7fb7f33,0x84eb2e474742e381,0xa4a2e74475e3a2e3,0xb66f89b58cd4f34,0x9f59b9bc7f80b50b,0x1df3cb5cbcb79f37,0xb7c1f55a3df79f34,0xca5fabd3df73b53,0x37372e38382db3f5,0x771da33a3558383a,0xca37378551da88a8,0x4f7a7a355a0c3a30,0x4df3550c55a7552,0xd1e5004dfec1e58,0xa3df31e59c01e50d,0xe50c55751510e56,0x30cce35b0e5ef3df,0x81e71e3533e5351e,0xc2e382e51d2e51e,0x532e5dbf532e51e3,0xe572e572e51e779f,0xe50c50c0e5a5f5a2,0xe190e193e13c5110,0xea1df0e1013b13b0,0x13c5112b0e12b0e1,0xe500e500e53e1015,0xe500e515100e500,0x51e91e11e005fe10,0xe11e51e02b01e11e,0xb19b1e11e52e152,0xf1cb1cb0e19b10b1,0x5b15b0e111f0e110,0x202fe13c11ee3df1,0x1e105501e41e1200,0xe1055010f02002f2,0x7b58550c0e505505,0xe500e57b58b58b5,0xb1dfa1e560f01e5a,0x550c0e5db1dfa55a,0xe580e5111e576f8,0x51510e520e5a0e54,0x4a4a4a2e40e5a55a,0x4a4a4a4a41e51e4a,0xa1e5aa443ea1e51e,0xb19b1e1546e5a44,0xf1cb1cb0e19b10b1,0xe13b13b3b1e1eb0d,0xe10c112d116d3df0,0x552e41e1246b202f,0xf5522da242d21e18,0x3b3e1455a5e1eb0d,0x3e13c5113b3b113b,0x13b13b0e190e171f,0xdf0e13b13b3b1e10,0x1109f0e12b0e1ea1,0xe500e53e10150e15,0xe515100e500e500,0x10cf6e109e100e50,0xc6b4c6b1e11e053e,0xe51e086f01e11e51,0x551512e52e152e11,0x50c0e55b5b155b5b,0xe57b58b58b57b505,0x1e560f01e5a0e500,0xb55b5b1e59b1df1c,0x85511e5db1dfa555,0x40e580e5111e5e9f,0xc51510e520e500e5,0x8eb0082e40e50551,0x582e580e484eb004,0xe01e51e480048004,0xe504081e58040881,0x1ab1b110b0b11546,0xb19b9b2e10b0b3e,0xb13b0e19b10b0b11,0xe13b13b3b1e11b13,0x817b17b0e1222df0,0x41261e0268e10d11,0x56b006b6b1e486b1,0xe186e16b8e10056b,0x6b42e14166006403,0x61e106b486b080e4,0x8405e11e080406b,0x7b147b7b440b0b14,0xb449b1e40b0b447b,0xb0e49b9b440b40b0,0xb451fab1e4a40b40,0x45b0e4932df2b44a,0x1e412e4140d1e45b,0x3e41414842404042,0xafde486e40454540,0x46b41e6b8e486e41,0xc1e486b86b2e428f,0xd0801e46b1c6b1,0x59b40b50b49b50e,0x50ab0e05000b50b0,0x57b485142df080ab,0x510e08010085847b,0x80e042e01018e00e,0x80e4847e01e40e0,0x540e5001e48e0850,0x553e0552e082e0,0xb17b1e1c0f411055,0x1a0e130e17b18b18,0xb0e1e92df2e1cd2e,0x1e43141311415b15,0x3032203f1e43faf,0xe1045354038e122,0xae180e180e140e14,0x264f1173f34f4e14,0x23421e15e41e1233,0xf3cf2e45e1323243,0x157f1181814141c0,0xf34f45b15b4148f1,0xf887f443af440c73,0x4118880df484880d,0x11484840484080e1,0x42d81c1188482e48,0x880df8880df82d84,0x484810cf167f1418,0x4fe13d2dffa2df11,0x1e11e040801f1f0,0x1e41e12002de1804,0x1521df0205af21e1,0xe19d3e14d2df03e,0xe102e100e100e14d,0xdf0e18c0e1eb2df2,0xe080e0151011fb2,0x180e040e05e15e04,0xe1780df0e158f3e,0xe1f80df8e100e10,0x1e11e0f1f53e164f,0xf01e1004585001e4,0x9e10e05053e005,0x7d2df0b5f0e08545,0x110101780df144f1,0x6af1f80df1a3f110,0x1a9f3e0119e0f1f5,0xdf780df0112e00e,0x1005501af780dff8,0x10100552e093f001,0x15b5b0e105501510,0xc1e15b15b01fe15b,0xe12d3e1e90df6e10,0x8482e41e1246b204,0x90df22d8242d21e1,0xe148487e1e90df2e,0x6e106e1002fe1cb0,0x501e41e12e01183f,0x10552e0aaf01e105,0x1410b0b6e105505e,0x16b10b10b0e19b41,0x1643df2e1743df2e,0xfe1ec11418b18b0e,0xe144f3e146e16b01,0x1e54e41e12244220,0x6e45e1220404224,0x524424421e1041e5,0x19b1e145545e16b5,0xe127f4119b10b10b,0x132f2e16b10b10b0,0x17b17b0e1d43df2e,0x6b2e141143e13114,0x3320e158f3e146e1,0x1220303225e41e12,0x545304430e43445e,0x132324323421e103,0x47b204faaf21e45e,0x3df2f4f27b40b20b,0x2f2263df233f2b6,0xf45f63b23b3bcaf6,0xb2d42d2383df283d,0xdf2d071df45b25b5,0x242429c35fa4f983,0x2d26262d9f0e277f,0xf35fa4faaf22d424,0x464246b293f5af05,0x2848428f442d446b,0x271df200f00f8626,0xb8f62d44bbf81cf2,0xb17b1e14848686f6,0x13b13b0e17b18b18,0xdf93e1ab3df83e1a,0xe13b13b3b1e1ea3,0x1a15b15b0e11b3df,0x3e1802fe186e10c1,0x1418844884460040,0x26002604801e41e,0x80640bbf8661e10,0x1005858001e1411e,0x18d3e108403e141e,0x11013b13b0e1ab0e,0xe13b13b3b1e13c0,0x3df0e12b0e1cb3df,0x7f01fe106e10113c,0xb1e1004085e03e16,0x6e05501c6bad0df6,0x1510552e0b8f01e1,0x501158e180e040e0,0x72f0e1643df3e105,0xb0e111f0e110f0e1,0x13d3df0e1d2f0e13,0xf6e111f6e14d3df1,0x1e1246b2a3f3e148,0x82445f21e18552e4,0x45585e110f55211f,0x57b48b58b47b50e0,0x80052e050e050e0,0x55b4a50c0802d3df,0x1018e01e4085a45b,0x50080e4841e01080,0x3f040a71df08be08,0x2e08be05501e4000,0x552e010e011e055,0xe5450e00e5]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 32 [0x14498034a2514498,0xab03251449870325,0xd514497732514497,0xb7032514d2d703a0,0x5149911d80326141,0x80325148a11d8032,0x411d70321951411d,0x325148a99803251,0x999803251470d998,0x2514799980325143,0x9980325141a99803,0x3261499703259b14,0x5149980385149970,0x8ab0325149987032,0x4298a8032514a98a,0x325149a8a803251,0x4d8a8032514f98a8,0x5101d48a80325140,0x8a803285148a8032,0x25148a7032d1d514,0x4d870325148a800c,818041153]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 734) (nx := stop_x_8) (decHints stop_P 3512 [0xa0e180e140e143e1,0x3d3df2e1ff3df2e1,0xe3df3e142e15b411,0x145e12d4be186e1d,0xf2e41e124426af3e,0x4556e403f0e4b71d,0xdf422042204221e1,0x1fe1855244224071,0xe141e54041e5040,0x100e10d0e1ec0e10,0xf2e13c2e1a80df0e,0xe3df0e10c0e14d3d,0x134f6e1a80df6e1d,0xe120020511f1f53e,0x82e54582e5451e41,0x5a80df020a4f21e1,0x502e555f52532e52,0x8542e58502fe100f,0xb0b559b505542e5,0xb50b0e59b9b550b5,0x55ab591fab1e5850,0x57b0e55d3df1d3df,0xb559b9b11e5857b,0xe49b9b550b0b150b,0xe484eb0048eb0082,0x510e51515582e580,0x3f46b004a8f58,0x503e54548484486b,0xf522e5804086b1e0,0xe5040800f502e5ea,0xe582e510e5155cf2,0xe1cb9c05fe10e542,0x1f1173f6e1a80df6,0xe18552e41e12332f,0xaf2a80df32335f21,0x45585e1a80df355b,0xe1ab0e1743df3e1,0x111f0e110f13b13b,0x1ff3df0e16c0df0e,0x157f6e110f6e13c1,0x5501e43e1200203e,0x5010f020caf21e10,0xb59b41505505e105,0xe0b9b2e0b9b0b149,0xb8af50b0bcb0bcb0,0xe8bcc3df6b3b53b6,0x48e0b8b8b5b8b5b0,0xf515f541e8b6b46b,0xe0b8b05fe0b78f88,0x1e8b6b5597f1e8b5,0xf243f2333df2f4f2,0x1b0b20b1b7b2e23d,0x3b626f29bf63f27b,0xfe81dfa183df63b2,0x7a0dfe5fa2f9bf9b,0xa2826262e21b26b2,0x21b1b22af2f81df2,0x1bdd0df81b1b661b,0xfa626281b81b4afa,0xfe5fa2f63f250f50,0xdfa64cfafbfe7feb,0xacca60af6f9f6dd0,0xe546f5155b0e5cc,0x3b0e5ab0e595ab51,0x55da1df055053b5,0xe500e500e55d0e5,0x5500e500e500e50,0x1e90e5001e50055,0x51e95e01e51e2b5e,0x1e01e51e02b2e01e,0xe580e53b5e502e5,0xe57b58b58b57b58,0xd0e50055a55a0e50,0xe580e580e580e5a,0x560f055a0e500e59,0xeb2b0e505565f91e,0xba2b002ba00a2bdb,0x2ba002b1e5a2b2,0x2b0aa1e01e52e2b,0x52b6e502b02b1e5a,0xb98b97b910e98919,0xe0993b03b0997b98,0x2e9ad991e0ed0e91,0x2b9000e98981e900,0x8e900908801e2ba,0xe099009909903e90,0x1e090990daf2b993,0xf09054f5992e00e9,0x2b2b4e0992b0006,0xb518c1f5433df815,0xb060f59b90b50b99,0xe0ed65f960f9cb5c,0x9a00a9889ad54f50,0x90550a2b2ba900,0xe05502b92b990099,0x90550fd02b0fda2,0x5fd0e50550055009,0x53b55b5b555b5b3b,0x8b57b500e500e53b,0x5500e500e57b58b5,0x500555b55b5b1e50,0xab510e55a1df511e,0xb53b0e5ab0e571f5,0x553b53b3b1e5053,0xbeb2b0e5055da1df,0x2e5a2b2ba5e02bd,0xe0fd2e01e51e2b6e,0x503e502e51e01e51,0x68f15101010b0b11,0xb99bab5e10b0b11,0x60b90b9269bab0b9,0xb7b97b2b891c8f12,0x3b13b0e195f5e182,0xe13b13b0e18a0df1,0xe150e161f0e12b2,0x16ab9abde1ab3e10,0x2b95fab71f2bab3e,0x961f61e1dcabdbab,0x8f2e196968a0df96,0xb592bdb2b1c2e1c,0xb7b7b597b7b02b0b,0x9f22df2b490b0b02,0xb0b90b99bab42b2b,0xb9a90b90b92b99ba,0xb2b5b95b2b2b92b2,0xb71f0e2b12b0eab2,0xb3b93b920f1e2b12,0xb993bab3bab992b2,0xb02b52b52b02b0ea,0xabab9a99aab2b2ba,0xab47f1c4c1c1e2b9,0xab2b0eab2bab9ab9,0x2bab2babab2b2bab,0xb20f2b9abab92bab,0x9a9a2b92b2b925f2,0x51f1eab2b9ab9ab9,0xb040ebc1f3571e2b,0x373711030718f452,0x2b8b2b8b2b7b2b11,0xc3f2baa3737a2b7b,0xa2b5b2b5b2ba2bed,0xaf61fab72b2b70e1,0xf2b71f73b1df71f7,0x3b73b7cd795fab98,0xe1973b13b197cd7,0x7171710eb575eb07,0x6f712b112b73e171,0xb112ba772b70cf19,0xda711761f2beb3e2,0x2b12b7a7afd72b7f,0xba2bacd1e1c3f2b1,0x9e1c4f1510102e12,0x7b2b8b2b8b2b7b2b,0x62f126bd2bbdbb26,0x1a2b5b2b5b2ba2b1,0x13b0e1ab0e171f6e,0xe13b13b0e1a1f13b,0x2bbe100e150e1fd1,0x162bbb60e1d5f3e1,0x1e161f2bdb2e2b1e,0x1bb6bb6fda62bfd6,0x112ba2ba2e162f4e,0xb90b99bab113737,0xb0b078af4599bab,0xb76b9040eb0b0b57,0x8914f0bf96b90b70,0x1ab2e182b7b97b2b,0x17172e171712eab1,0x11ab9ab7ab0e1717,0xabebab2bab2babab,0x32f73b73b732f7dc,0x761f6b973b13b197,0x5eb570eb71f70e2b,0xf72b761f6b711707,0xbf919197eb76b32,0xb2beb2b61f32f1e1,0x81f2b533df002f2,0xb2b0b07b2bd23df,0x2bc63df026f2b7b0,0x3bd6f3b163df042f,0x3bfd05b2b5b0fd2b,0xb36f2b61f61f2b0e,0x2b2bfd1e3ba6fbbb,0x2bbb2b086ffcf0fd,0xb2bfd2b2b1e3b20f,0xf2e3b02b61f025f2,0xe3b00afbb00e3bc5,0x50fd2b02e3bd6f4,0xcb4e3b0505031f50,0x9c8f0bf90e3b0505,0x3f2b2b62f1e01e3b,0x92b91e01e3b0550c,0xe3bd6f2e3b05502b,0x551105500e3b1e05,0xe500e501515500,0x500e505500e500e5,0x3c0e53b13b5e100e,0x100171713b53b5,0x151196f717d5f2e1,0x4cfb0112e0500e51,0xab0e5ab502e54cfb,0x51e0fcf0011071f5,0xe53b59a1df502e50,0x51e15510103b53b0,0x3b1553b1fa1df505,0x2e52b1df2e5053b5,0xbab00e500e50e12b,0xb9b5ab0b50b0b559,0xe5055050b50b0e59,0x9b9b2eab057b57b0,0xb50b0b553b0b3bab,0x2e0abdbebab9b9b3,0x2e5eb2b2bdb0abab,0xab0abc2f510e5150,0x71f2bab00eab0ab0,0xabab5abab2b95fab,0x61f00abab0500e5,0x53b5ba1df502e51e,0xb55ab0ab03b53b0e,0x3bab0b1df50551ea,0x561f2e53b53bab55,0xbc1f352b0eab2b2e,0xdf31c2b115a111ce,0xb2b1eb3a3eb1ae62,0xb06aab2b1caf2f8a,0x3b3b1c092b6a3b03,0xe0082df91c2b3b0,0xb8b2b7b2b0e00e2b,0xbaa1e0a2b7b2b8b2,0x2b5b2b5b2ba2b882,0x8eb2b0052b5eb00a,0xba080e082ba00a2b,0xba002b0ebeb0a2b2,0xa2e02beb02e2b002,0x2b02b1e01c02b01c,0x2b2b001c0e03bf00,0xdb15c0f0c0f002b0,0x89d59d84d51db353,0x1510050e050e054d,0x8b07b00e508c52e0,0x5b05b01fe07b08b0,0x5e0ebdbebdb0e0a0,0x580e500ebdbebdb,0xc3e0b0f55001e85e,0xc51e0554e0552e08,0x3df78db11540e08,0x7db14118438f75ac,0x2aab48a88ab4147a,0xb03b092b2a3b03b0,0x7b40e00e40e092b3,0xaa1e0a47b48b48b4,0xa45b45b4a41c82b,0x80a002e400545db0,0x404db01e482b0e0,0xe04db01e42b004a0,0xe0402b1e080408a2,0x8db158c080040444,0xe05448588451485,0x452e01510050e05,0x7b08b08b07b00e5,0xe40e0a05b05b01fe,0x47e00e5851e45e01,0xe0552e083e05501e,0xc88db0e0450e0553,0x4516f8558db11558,0x852a858a25448588,0xe544588a1ca151a,0xeba47b48b48b47b4,0x41ceb040a84aa040,0xb55b504a45b45b40,0xeb4a4a4eb2e40db5,0xa484db1e54a0e4a4,0x4482ea8552e484a4,0xaa551ca44a855a8a,0x5576f855c0f0e458,0xe85188db8dbd4f3,0x7a858a353a850e85,0xb0e58c8588a1ca75,0xadbadbebaebdbebd,0x1e5dbaadbebaaeba,0xeb8bdb8beb7bdbdb,0xa8dbaa0db0ebaa7b,0xbdb5bebaa1ceb0a0,0xa0db5b55b50db0a5,0xa8558a88a8aa8a88,0x1c1ea855a80ea82e,0xf1c158c0e858aa55,0xfcab511c24f5633d,0xb53b005ab2b8d58d,0x3b005b1f0b1f0e03,0x1cfc2b02b52e03b5,0xf4e080cb1df4e02b,0xe05f8f50a2b2ba3b,0xb1e08b07b08b07b4,0x552e0edbe05501e2,0xe0a05b05b0e00e50,0x50e02b51e00e5054,0x540fa951caa51caa,0xb0e0aa0500a592ba,0x60f0550065f9553,0xba00a2b880e2b50e,0x2b0a02b1c2b1ea82,0x2b0550a2b2ba1c,0xb2b7b2b8b2b7b2ba,0xa2b05502e2b002b8,0x50a02b0aa3e0aa00,0x2b5b2b5b0e00e505,0xb0a2b005b55b500a,0x2b02b50e01e50a02,0x5057b8b8b7b85850,0xb0e5bcb0e5b05050,0xb7b055ae07b8b8b7,0xb7b8b7b8b7b8b7b8,0x8b7b8b7b8b07b08,0x150e5b0553e0556e,0x23df11e5804df355,0x500e50d0e5ec0e5c,0xdf51510e53a0df0e,0xb55b5112e5055bc3,0xebdb5b55b50c0e55,0xfeb003a0dfdbebdb,0xeb0cdbeb00db3a0d,0x8503e5850cebdb,0x7b2e51d52e800fb8,0xc81e08b57b58b5,0x2e5e8f5a2e50c08,0x2e5f8f501c0850f5,0x550c2e502e5bb1df,0x55b0e55b5eb1df5a,0xb48b47b40e00e55b,0x5b4a40c08ee07b48,0x1e45b2e05b0a45b4,0xe4a41e0801018e0,0xdf0401c1df08ee0a,0x18e08ee01e4000c1,0x2e041e087e010e0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 32 [0x5433d703251414d7,0x8032514e3e7030c2,0x1491d7032851491d,0x3219514b0d80325,0x1424d8032514b0d7,0x803251424d703285,0x514cb703219514cb,0x46a7032614ea7032,0xe803261489703261,0x2970d8032514a9f3,0x32851470d8032514,0x21d8703251470d80,0x14f921d803251429,0x8703251421d80325,0x429398032514a939,0x325149a39803251,0x14396032514f9398,0x3980328514398026,0x514a931d87032514,0x80325149a31d8032,0x514dc8703251431d,28722]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 734) (nx := stop_x_8) (decHints stop_P 3367 [0xe19b10b10b19b1e1,0xb0e1ed0df1cb1cb0,0x12d15b15b2e13b13,0xdf6e15b0e19c15b,0x1200202e12d6e1ed,0x2d21e104801e41e,0x7b08405e11e02d02,0x1df8e05e7b0b8bbe,0xe01e7b000c1df03c,0xbab0e0ab4e03e7bd,0x7b05e7b07b1e01e7,0xb010fb1df0e0107b,0xcb0e09b00b00b09,0xe05b05b0fd3e0cb,0xc61f95b03b03b05b,0xb99e0a2b2ba5e091,0xe0fd6e0fd8e02b92,0x3b0e1ab0e18d3e1b,0xb3b1e13c011013b1,0xb0e1cb3df0e13b13,0xe1013b1eb3df0e12,0xf5e1005e106e13b0,0x2e1cc1df2e1bc1d,0x2b92b91e1004085e,0x15e0ec1df01e19e0,0x1108e180e040e010,0xb10b10b19b1e11e0,0x1e110f1cb1cb0e19,0x5b0e111f0e13b13b,0x19c13b1fd3df15b1,0x1dfae110f6e13b0e,0x1e41e1200202e1dc,0xf020ccf21e10480,0x7b1e108405e11e01,0xb13b0e17b18b18b1,0x13b15b189f811a13,0x115b13b3b115b13b,0x15b3df0e13b15b5b,0x1d1df95e1a6e100e,0x4894464941e1abe1,0x268482e41e141894,0xd1df8661e1892689,0x91e1419696896442,0xd1df2c893d1df2c8,0xb1e14a4a3e141e10,0x1cb0e19b10b10b19,0xb13b15b1690df1cb,0x3b15b15b13b15b13,0xf6e100e15f3df0e1,0x21e19a0df8e1690d,0x1e18482e41e1246b,0xf29a0df8249a0df2,0x8485e1690df2690d,0x12b8c1df0e2b12b4,0x3b0e0ab91e2bab9,0x3b0e05b02b0e03b,0xb2b93b2e03b3e03b,0xb4e0808d1df4e092,0xb93e02b02b8e02e2,0xe02bde02bee02b92,0x1dfaa33df2b1a08f,0xb2b0b2b9b2b12b9c,0xbcb0cb060fa9b2b0,0x2b5b05b0fd2b60f2,0xb05ba5b2b3b1e0ed,0xb002ba00a2b882b3,0xb089d1df0a2b2ba2,0x2b802e2b002ba002,0xb1e0ed02b0eda2e0,0xa2b4e0ed2b060f2,0x7b010e0c33df010e,0xb03b0e07b08b08b0,0xb03b05b0adad1e03,0x3b05b05b03b05b03,0x2ce6f91e098890e0,0x1df90d1df2ced1df,0xf2b2bcd1dfa1e0ad,0xf9c9f9ecf95e0ab1,0x2b91e0ecf0c9f9ec,0xe0f6fb1f00fe02b9,0xf1e006f098e0b1f7,0xd33df0100a9e0b1,0x9b00b00b09b010e,0x3b05b0e0cb0cb0e,0xb05b05b03b05b03b,0xecfc9fc9fecf0e03,0x1eb1f9e01eb1f5e0,0x20b1f04fe0b1f6e0,0xb40b20b47b2bd29f,0xb64bf2aa0df19f27,0x5b4cb2e63df63b23,0xf2f1dfdcf2cb45b2,0x3df0f1df33f2a83d,0xf219f229f2424207,0xdf26262be1dfae1d,0xf1df2ba0df424ba0,0xb464244b2ce1df23,0x49e1df44ba0df44b,0xb7e1df626bcf2848,0xe1df2ca0dfca0df4,0x1dfbb8e1df4b24bf,0x6bb6bb6ba0df441f,0xf6f33df64bf64848,0xb67b1bbf2df63e1d,0xf1df1e3b7b60b1b0,0xb3b5b3bcbcb0e3be,0x9f1df4bcb3b5b5b3,0x63df642f4bb83df6,0xf66df1df61b66b6d,0x64b607f2e3b67e1d,0x1b6cf1df6002df6a,0xfd0df4b1b1e3b61b,0xe0df1baf1df4b1b,0x3bef1df3b0e0df1b,0xd0df3b3b4b64b65e,0xa3bc5f6e3bff1dff,0xdfe02dfdcf04ba4b,0xdf0904df143df312,0x2dfd02dfc02df4e1,0xb00b4b7b09f2df8f,0x7a0df5bf4b7b4b0,0x53df03b03b09f1df,0xcb4b5b05b4bcb02,0xf0a0df4b9bff02df,0xb02dfa02df4b0a0d,0xbb902df8e1df4b4b,0xdf4b4b480dfbb00,0xdf4b01cf112df048,0x4b4b1e0df4b4b1e0,0xb4b480df4b4bbb00,0xb04b0a0df0802df4,0xf4bf02df1e04b00b,0x2dfbbfbfe7febf5b,0xdf3e0480df4b001,0x10480df480df4b48,0xe30e1ab1ab19b1ab,0x672df131333b33b0,0x36b3032b0e32b0e3,0xe10b0b11ab1e100e,0x18b133e10b10b132,0xb09fe130e130e18b,0xab9ab9ab1e13ab3a,0x2e15e32b31e19ab9,0xd0b2df111e2b1e19,0xe19d0e100e132e10,0xc2df0e1e0f0e18c8,0xbdb9b3149f100e12,0x20b30b3229b40b30,0x18db7b37b4835e12,0x3320e149fce14d6e,0x4db444d49d443e12,0x2329d323e0f21e18,0x114f2e14db485e13,0xb18a0df13b13b0e,0x1ed3dfdb3df110b1,0x3b3b1e100110b10b,0x2b0e1943df0e13b1,0xe16c3df0e140f0e1,0xb9ab08fe1ab3e100,0xb99bab0b99bab6a,0x2b14fab8d2bab3e1,0x9260b926dcabdcab,0xa0df96940f61e10b,0x7b2b891c8f196968,0x1c11c8f8e182b7b9,0xe100e132e12b1c2b,0xe1ac0e10c8e1ec0,0xe14da43df1100e15,0x3e1ac6e1ec2e10d3,0x43e1233249f1149f,0x39b484db440d4ec4,0x23ac21e10b89b30b,0xdfc12df223232ec3,0x10bec0b3220b3b12,0xb4837b3884db48de,0xab0ab00b00b00e17,0x3711ab0ab00b00b0,0x6b9d804d6e02e137,0xd7e0e0f6b8c88c,0xb9b000b00b0b009b,0x13b11e03b03b0e09,0x72e1807b07b2e03b,0x117172e10101711,0xd6b100e14d5e0110,0xf00114e09d86b84,0xb11e010101016e0e,0xb10b1ab1ab10b10,0xb1e486b1415e0ce1,0xb0b119b1e15e06b6,0x13b0e19b9b110b10,0xb2e13b13b0e1013b,0x1002fe1011817b17,0xe46b42e1413e01e,0x5e15e06b01e13e08,0x3c6b2e13737111e0,0xec80d0d6b3c6b1e0,0x56b00ac6b0c80c6b,0xb5ab70bec0b80058,0x843dfab6b0b50b7a,0x3c7103c1711711ab,0x11011ac717ac2e1,0xd6b3c6b000d6b2e,0xec86b80d6b10d0e1,0xb0d9b6b00d6bec80,0x100bec0b89b70b79,0x71e03c06b0ac6b01,0x73b0022df122df1b,0x1013c183b3c3b01b,0x84c03b1973b19710,0x90e17b1d877b7880,0x10b2b7b17b40b30b,0x143434147b37b40b,0x99643b93b460e2b4,0x2b0eab943bab3bab,0x9b1eab041c2b2b40,0xb92b99bab0b90b9,0xb45b42b90e4a90b9,0xb2b91c2b2b92b2b5,0xb44a494ab44ab1c2,0xab1c41c2e4ab40ea,0xab2b0eab2bab9ab9,0xb2bab2babab2b4ab,0xf2b6b2b9abab92ba,0x99a9a2b92b44622d,0xb1cab9ab2b9ab4ab,0xf7b40b00b842b42,0x7b07b40b9d0b87bb,0x9d84d8c414343414,0xf418149d89d40804,0x9d8b0f4084d4d4b0,0x89b40d922df17f04,0x7c0b7ca89b40b80b,0xab1cab1c2b7ca80b,0x4a85b45b4a82b47f,0x7f3e41c41c48485e,0x484841af44922df1,0x4d48c44d49d8484d,0xc9d81c81c884844d,0xc87c88c88c447bf8,0x481c47f1c7c84487,0xb47b47b40b10b448,0x12e4147b17b40b40,0xab94243b43b421e4,0xe4040eab443bab3b,0xb40b49b1eab0480,0x44a40b40b0e49bab,0x2df2e45b45b0e42b,0xab44aba22df0e4e3,0x4ab7e40eab4ab1e4,0xabab2b0eab4ab4ab,0xab94ab4ab4abab44,0xa2e4c22df46b49ab,0x4ab9ab9ab4ab49a9,0xb47b47b40b10b2e,0x412e4147b17b40b4,0x414148424040421e,0xb49b1e40480e403e,0x40b40b0e49b40b40,0xb0e42b4ab4ab0e4a,0xdf00fe44d1e45b45,0xb41e6b8e48ae4e22,0x86b86b2e4d22df46,0xb1e46b1c6b1c1e4,0xcb0bcb0b0b0e5b1e,0xfb22df5e0b7b3e0b,0xdf522df9e1df232d,0xdf622df51f51fc22,0xb7bf28f432dfd22,0xdf5e0b7b0b0b7b1e,0xdfaf1df51f51f032,0x802df4af532df132,0x2b51f25f51f332df,0xf1e2b12b8d0e2b1,0xb00b92b2b3b93b92,0xb2b0b2b7b2b7b2b0,0xbab3bab997b07b90,0x8d0e2b02b0eab993,0x9a99aab2b2bab02b,0xb92b942bb32df2b4,0x2df1c2e2b9ab51fa,0x9bab9ab9ab7c1c83,0xab2bab0b99bab0b9,0xabab2b2babab2b0e,0xb92b92bab2bab2b,0x20f2b9abab90b9a9,0xa2b92b2b9332df2b,0x95b2b2b92b2b99a9,0xab9ab90eab2b2b5b,0x1e2babab2b951f0e,0xec80d0c414343414,0xd41814ec8ec40804,0xb8045854080d0d41,0xb50b87b57b40bec0,0x848ec2e47b1d7b40,0xc0e40c41c41c4ec,0x22df17f44e22df44,0x48484922df4d17f9,0xd40c40d4ec8480d,0x89b40b89b484840d,0x2df0cec81c81c80b,0x84c84c80c80c4443,0x80b4c632df732dfa,0x2df84480bec0b4ca,0xc2ba32df1c4c1c83,0x84848ab1c2b4cab1,0xa85b4c32dfd32dfa,0xb00b00e45b0c5b4,0x2df3000b10b01100,0x13f0010e0301094,0xab3bab1e03b03b0e,0x4eab1c0e02b2e03b,0xb0e09bab0b90b99b,0x97b2b89080e00b00,0xabdcdcab5e082b7b,0xb2b6bab00eab82e0,0xb2eab0ab0ab1e082,0xabab00abab2bab2,0xb6e0b80df00abab0,0xb3e0ab0ab00ab0a,0xb00b0343df7000b1,0x80010e0701011000,0xb3bab1e03b03b0e0,0xb4eab80e042e03ba,0xb0e09bab0b40b49,0x7b47b484080e00b0,0xab1e0ab44ab5e084,0xab1e01e4800eab0,0xabab4ab42eab0ab,0xe0800abab00abab0,0x12e0ab0ab0ab0ab6,0x1018e00e510e030,0x43df2e0ac0e00c2e,0xe8ac87e01e803f5,0x5001e8ae0850e0ac,0x89b50b59b4c50d0e,0xf0e0552e0ac2e00b,0xb0050b5f32df042d,0x5ab51e0553e00b00,0xb857b5880550ab00,0xe51800e3188057bf,0x17ec8ec80303ec80,0x80c8ec8443dffb17,0x4c04c10e508ac80c,0x3ec0e383389b0d0d,0xac383ac83737ec0e,0x3342df385442df88,0x70dfb8338342df9d,0xe54c80d8ec88ec87,0x50d50b50b50d4c81,0x58ec383ac837370d,0xb5542df642df8335,0xf7fb780bec0b3850,0xdf5842df7755742d,0x558cb0df7d1f5cb0,0x8858bfb858b588fb]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 32 [0x14a92b8032614c97,0x8032514792b80325,0x5142b7032195142b,0x7032514a9b5d8032,0x1479a98032514b5d,0x703251429a980325,0x9b14a98035149aa9,0xa97032614a970325,0x30c2514a98038514,0x14a987032514a980,0x3251449d7ab0325,0x79e0d803251459d7,0x32514e0d7032514,0x7b79703251429798,0x325149a79803254,0xa797032514f1d798,0x32514f9798025141,0x4798032514c47980,0xb032514798032851,0xa479770325147984,0x70325179703252]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 734) (nx := stop_x_8) (decHints stop_P 3186 [0x1b7b2aa0df752df2,0xdf1b0b28b0b652df,0x2bde42df27b7bd42,0x33df63b23b6a42df,0x42df2bdbdf42dfae,0xf43f2c83df352dfb,0x21b26b2043df052d,0xe1df2752df2e42df,0xf2a2826262be1dfa,0x2dfd9f2852df452d,0x1b1b661b21b1b2c4,0x1b522dfa1b2e0df8,0x230f30fa626281b8,0x52dfa902df2552df,0xf6252df62e0dfa61,0x315b131ccacca6a6,0x3582df933ab322f1,0x33b33b0e313fab1e,0xf3030e1572df1313,0x30e131e100e3382d,0x32e137e130e130e1,0x91e11e309fe130e1,0x192e15e32b31e15e,0x9f0e33b0e11e2b1e,0xb338b38b8b337b38,0x2df0e31e147e37b7,0xdf84e3892df0e30a,0x15e3e52df91e3862,0xe1062df73311cd13,0x62df0e3562df0e31,0x11333e1313131311,0xe471142e3813312b,0x175e3a3311384eb2,0x7b78974a4a171714,0x77b7b998b78b8b99,0xf9971e1973b73b79,0x9976b3df9071e1f0,0xdf93711717171710,0x173e11d1df911962,0xe9118e9779717171,0xf2b9971173799379,0xe9797997997362d,0xdf0e9662df0e90e1,0xb191911992b11ad1,0x99b389f962df31e2,0x2df90b30b0b762df,0x3cb3cb3cd39b9bf5,0x30e1f0f062df7cd,0xdfc1f36f3df462df,0x33e1313131310262,0x9911993393131311,0xfa311789892b92b,0x19193a3ad0f32b3d,0x13c1012ba2ba1919,0xe0ab0e090ab03c10,0x472df101003b03b0,0xe134e12b0e02b0e0,0xe133e100e100e130,0xe11e009fe104e130,0x5e02b01e11e01e91,0x9b03c3e01e102e1,0xcb0cb0e09b00b00b,0xe1933df05b05b5e0,0x13132e101013131,0x2e02b92b90113e01,0x1016e0d62df0011,0xb3b1d0f3111e0101,0x13b13b15b5b115b5,0x1317b18b18b17b1e,0x5b15b5b1133e130e,0xab3130e130e132e1,0xfab1e3682dff2f33,0xb1e1333b33b0e313,0xe1572df1313b13b3,0xfe100e3482df3030,0x1e11e30e132e1300,0x5e31c31e184eb2e4,0x14a4a1e1072df2e1,0xb13c0113b13b1001,0xe130e131e13b13,0xe130e133e100e1,0xf2f0ab0102e102e1,0x1003b03b0e0ab0e0,0x72df1013b13b3b1e,0x7fe11c0e02b0e04,0x21df6b1e11e00e10,0x72df01e11e01c6b6,0x3b1e01e102e15e01,0x11e3b1e10e3bcb0e,0x6e11e3b1e10e3b5e,0xb5e11e3b1e1272df,0x372df3b8482e41e3,0xb119b1e148485e3b,0x9b119b9b110b10b0,0x10b0b113b0b3b19b,0xe10b10b1319b9b3b,0x30e130e17b17b133,0xab04fe1ab11ab5e1,0xbab4ab4ab1e13ab3,0x1333b33b0e3dcabe,0x3b3b113b1672df13,0xe300e32b0e36b311,0xe15e36b31e1036b0,0x3b4eb481e1772df2,0x7b60b2b0b67b2b0e,0x1df6f63df6a42df6,0xb372df3bcf2df63e,0xf65b2b5b6d0f2b3,0x2bd83df6d62df2bd,0x62b66b6b33df681f,0x2b62e3b372df3b1e,0x6172df6972df61c6,0xd0f2b2b1e3b62bbb,0xb80df2b622df2b2b,0x3b07f2e3bb80df2b,0x72df4e3bbb6bb60e,0xe3b2b1c2b1c1e3b8,0xb3df1101e3b19190,0x1019191131f911fc,0x2df0e131f9ac3df1,0xfd72df111e3b9177,0x12b10bc1df11882d,0xe3b01e72df1072df,0x72df02b92b909901,0x5e3b872df2e3b09f,0x3bf2b00e3b2b02b0,0xb8b2b8b2b7b2b1e0,0x301013e086e07b2,0x5b2ba2b1010fb1df,0x2b882b5e0a2b5b2b,0xba00103013e082e0,0xdf0f2f0abae0a2b2,0x1e2b0013f0ab0782,0x8e01c03b0e03b8e0,0xb1e01c9e03b0e03b,0x30e130e131e12e02,0xe130e133e100e1,0x13b13b1003e152e1,0xe136e13b13b13c51,0x1e1300301103e139,0xebeb01c6b721df6b,0x1e1f2f3ab0e3ab30,0xe31e03030972df3,0x3b33b0333b0a72df,0x82df33e1e72df2e1,0xbeb03b13b0e13b11,0xeab0e12b2e31c30e,0x899bab0b90b99b1,0x7b2b89889890b00b,0x900595eb0082b7b9,0xb0b1ebf62dff2f3,0xbab1f2f1eb0b0b39,0xeab89eb006babdce,0xbeb0eb2b2b6bab80,0xab3eb1eb3eb1eb0e,0x91f0eab13fab9ab0,0xab2b13fabf2f2bab,0xb0abab3e0abab0ab,0x1e091f02b0b80df6,0xeb3b0c72dff2f66b,0xab9ab93b91f3b06,0xf9991fab0abf72df,0xbab993bab282dff2,0xb1c80eb2b03b91f3,0x10eab2b2b1ceb2b2,0x10b19b0e13b13b0e,0x3e1cb1cb1019b10b,0x100e15b15b1a62df,0x1e11e006fe13b13b,0x2df01e11e02b92b9,0x11e01e102e15e098,0xb19b15b13b13b15b,0xb1cb1a1f19b10b10,0xe15b15b1d0f3e1c,0x699606fe1c4f0e10,0x9b80df92b92b91e1,0x9d0f6a1f2e1b80df,0x2e1d0f19696d0f96,0xe32ba2ba1e1b82df,0xb8b337b30c0e30c0,0x1318e37b7b338b38,0x4e3433692dfa3373,0x3c82df81e3f82df8,0xa33730302e30300e,0x1e3e82dfd82df33,0x742e381e3a00fe30,0x5e3a2e384eb2e474,0xb00c004a4a2e7447,0x9b9b000b00b0b009,0x3b03b2e0cb0cb0e0,0xa5e038380e08c1e0,0x8c6e0a88abe0383,0xe35b35b3003302fe,0xdf9d4e35b05b30c0,0x300e34d4d1e36c2,0xf33030e1731e11e3,0xe3001e35c2df3c2d,0x37b38b38b37b30c0,0xb35b5b1e3731e17e,0x13131e1692dfa335,0x33118c11333e1313,0xb2e471141e364f11,0x4175e38c3311384e,0x7b8b7b4eb4817171,0xdf3e80df30e7b0b,0xf3e80df3e80df3e8,0x8e2df4ab3ab4e52d,0x4c82df37b192df7b,0xb9e2df4b4f3ae2df,0xdf7b34341e302fe7,0xf4392df342e7b192,0xb3a3a3e7b3737387,0xe7b798f7292df1e7,0x4ab31419a0df1411,0x99fab0e43703df0e,0x13b0e1223b33b322,0x1e1047344032e13b,0x130e17b18b18b17b,0xe1415b15b3e170e,0x172e1400fe170e17,0x21e15e41e123320e,0x11e45e1323243234,0xe03df1e434433b0e,0x37343738e2df1e43,0xcd130e1062df7334,0x5b311447344731e1,0xb48b48b47b4115b3,0x5b0e10e3741e3447,0x1313170e472e45b4,0x4114311311311313,0x6e41144334341731,0x4437374343443117,0xb0e5b1e417174141,0x8b492df8b7b0e5bc,0x433e12332192df7b,0xe17b8b8b7b0e5b43,0x17cf7e17b8b8b7b9,0x7b8b7b8b7b8b7b0e,0x2321e18b7b8b7b8b,0xf1e431412d142e13,0x3032227f1e43723d,0xe1048344038e1220,0x17b18b18b17b12d0,0x15b15b8e1a0e130e,0x792df2e14ce13114,0x1e15e41e123321e1,0x1e45e13232432342,0x3833df1e432d2e43,0x30303cc39e2df1e4,0x332e40304162df34,0xb314d7fb7f334400,0x34345b32d4145b45,0xdf332e434434342e,0x47b433443a2df2a2,0x4a41e3447b48b48b,0x5b414b62df41410e,0x37ae43340e3445b4,0xd1e43a3a43434437,0xab72b2b73e47eb7d,0x7104df8d1a2df40f,0xd714fab292df2b8d,0xdf0037cd73b73b7c,0x371e3dffb3df4b92,0x70042b9c1df8c1df,0xdf070e1973b13b19,0x10dd24f77c3dfc92,0x5a2df37117171717,0xc1dfcc1df117a2df,0x11072df11cd1137d,0xf16a2df712b112b7,0x8b2b7b2ba772b767,0x3e2b112b8b2b7b2b,0x7aa37a2b40f2b40f,0x7aed72b7eda71173,0x5b2ba2bfdc3f2b7a,0x12b12b0e1a2b5b2b,0xba2ba11c3f2bcd0e,0xe43204df1e434432,0x43cc343cc3ae2df1,0x32e49cf344562df3,0x3f533e82dfd82df3,0x434342e343402e4b,0xa2df9a2df332e434,0x4145b45b3143344a,0x8b47bbe43345b32d,0x43434437378b47b4,0xf1e4334433a43a3a,0x14d92df47eb7c92d,0xe35b4145b6e410e4,0x30d0d1e3304dfec7,0xe1731e11e30300e,0xf03353ef3df53303,0x335b55b30033733d,0xc1331d15b35b30c5,0x131710e310e3133a,0xc11337cf0c11317,0x373f34f11792df11,0x7b384eb2e471146e,0xc331138b37b38b3,0x1730f4e3992df8e3,0x4811331173171714,0xe35b3f92df3a34eb,0x39b3e7b0e15b35b0,0xe0df30b30b33e0df,0x4d3f3d3f4862df33,0xf38b492df8be03df,0xf456f3204df4f82d,0x41e38b8b7b7b833d,0x8b0e7b492df8b343,0x8b33af4ba2df347b,0x8b37372e8b7b7b6e,0x8b3a3a8b8b7b7b8b,0x77af71a2df8b7b7b,0xba2dfac37b8b7b8b,0xf0e375f3392df1d3,0xf030c7cf0c737375,0xf2a2df3aa2df9a2d,0xc5b335b30303a2d,0xcac771dac331d5b,0xac331dac1dac1d1e,0x5f0c30c30c0c3737,0xf0e34a2df3375f37,0x6f76a2df70c70c75,0x38a2df2e0c733779,0x3f2d34f0c5b0c35b,7]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 32 [0x61d7032514f961d8,0x325149a298032514,0xd2980325141a2980,0x514f929703251450,0x98032504e1429832,0x261429703259b142,0x2980321951429803,0x325142987032514,0x4c2d7703251297ab,0x325141aa2d803251,0xa4ad8032514a2d70,0x325144ad70325149,0xd70325149ac0d80,0x3251414e7032514c,0x1409703251424e70,0x3219514e1d80326,0x1469d7032514e1d7,0x32534e149a80325,0x149a703259b149a8,0x8030c25149a80326,0x149a8d0d0325149a,459557]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 734) (nx := stop_x_8) (decHints stop_P 2707 [0xe15e05e45e15b141,0xe140e183f0e15e08,0xe14ae100e100e140,0xe11e01e1002fe103,0x15e0401e11e01e41,0x4115b45b4113e05e,0xb0dfa9b40b40b49b,0xdfaab0df4cb0cb0a,0x1d03df43b13b1a62,0x4141005ba5b4000e,0xa2df141143e1a101,0x4a004083f1ea2dfd,0xfa011004801e4811,0x141a1e0c0f040c0,0x13c10100a400101,0x3b0e0ab0e080ab01,0x113b13b0e1003b0,0x170e176e180e040e,0x170e173e100e100e,0xe1004fe100e100e,0x1e11e01e41e11e0,0xf11e05e15e03b2df,0xb30c18cf10c11c2d,0xbd3227b48b38bdb7,0x5b35b4a35e122bd3,0xe14d0e19d6e1adb,0xe137e1cc0df0e10,0xe18cbe100e14c2df,0xe41e123320e18cf4,0x8c3238c21e184db2,0x8c004db487e13232,0xe0e13dfd13df005b,0x8c03fe0b0f0e080,0x84ddb1db1e31db4e,0x1018e04d89ddb9d,0xb5e03db3db3e013e,0xe86e082e033db33d,0xcb10106fe08c6e01,0x1fe11e01e15e0101,0xdf01e11e41e11e01,0x3e0ec001e11e05b2,0xe09b4d004d00b0b,0x808b08bae00b00b,0xb331db33db33db0e,0x2e03db3db5e0331d,0x1ee084d89d88be08,0xb8c88cdbe0f80010,0xfe0e0f2e014e09dd,0xb30b0b339b1e302,0xb339b9b039b9b33,0xe39b9b330b0b030b,0xe3731e11e30b30b0,0x3114d2e1837b37b0,0x33113132e131312e,0x471141e30e158f11,0x70e30300e384eb2e,0xe38c0e3e0f0e31e1,0x130378f88f1e3001,0x71714175e3e0f331,0xb09c1bf8bf4eb481,0xf07bb0f0b00be0f7,0xf0173df7b2dfb42d,0xf0af2df2b2df4e1d,0xb03df03b03b0d62d,0xf08c8c5b05b8c8c0,0xe0fe0fb0f04f5b2d,0x1df8b2df1b2dfb0f,0xdf003b2dfc42dfce,0x8bf5b2df01e8c172,0xfb0f93f5af05f1bf,0xe0f00b0fe0fb0fe0,0xf0b0fe0f07bf2e8c,0xdf1e0cf1df006b2d,0xc09b2df8c02afbb2,0xc0e08c8c3e08c8,0x3b0e07b08b08b07b,0xe3df2b3df5e03b0,0xb13b100003df93e0,0xdfa005b05b5b3e03,0x71101017171e1c13,0x1171173e137113,0xd84d89d84d82e011,0x1ae01e80011b0f09,0x8c7e09b2df8c0e01,0x118c00115e00e10,0x7e00d0e0ec4e0101,0xd13df0e00c2e01e1,0x3349f133c80df2e1,0x10101010e010e01,0x113370f1338cf1,0x80df0112e0f1f511,0x55017fc80df70fc,0xf001109d335354d3,0xcb2df30e0552e08b,0x10015101013e0505,0x50c2df3055011051,0x9b00e51e18c3353,0xb00b0e09b00b00b,0x7b07b2e0ab0ab2e0,0xbebdb27f27f2e080,0xebdbebdb5e0ebd,0x3db15351db580e5,0x4d50e084d89d887e,0x9d0e0552e0e0f7e0,0x1e0558e0505db2df,0xc5e0f80550100515,0x1fe04d058c89d58,0xf5e0cb9c2e0e13df,0x22dfc80df70fc80d,0x42df55c80df05509,0xdf00552e01bf2e03,0x5500554e0558c2,0xf0570f559c2df055,0xb9b2e0b9b1e0bf1,0x2df30b0bcb0bcb0e,0x8b903df73b33b7f6,0xb8038b8b5b8b5b0e,0x8b37377e0b189b39,0xb3a8f8cc2df381e,0xdf1e8b5e0b8b03fe,0x2df11e8b7c2f7bc2,0xc19d2df15b10c1ad,0x88bdb7b45b5b1e10,0x2bd5cbddb227b48b,0xe1aa5b45b4aa5e12,0xe100e1b0f0e1e0f6,0xdf2e18c7e1821df0,0x2df4e18c00fe1ad2,0x2e41e1246b22e19d,0x28ca248c21e184db,0xb14aa4aa7e15c2db,0x9b05b5b01009c005,0xb0cb0e09b00b00b0,0x5b2e03b13b11e0c,0x1b0f1e0f1e18c05b,0x100118c18c2e1010,0x112e01e8c0114e01,0xe010101016e08c00,0xb2e13b15b14108c1,0xb43b422ab2e4ab43,0x42e13b13b0e1223,0xe140e143e10470e4,0xe174e145e170e170,0xe41e1244207fe170,0xe172724424421e15,0x3b15b45b43b11e47,0x4cd79b40b40b49b4,0x15b1d0f7cd4cb7cb,0xf3df4070e1f0f45b,0x1717141410438f77,0x14a474717141143e,0xfa71178482e42b1,0x1cd2b7a7af0f744f,0x14a4a12b12b1f0f4,0xab03b2e13b13c10,0x3b03b0e0ab0e08,0xe040e0113b13b0e1,0xe100e170e176e180,0xe170e1272df0e100,0xe11e00bfe102e170,0xfd2df01e11e01e41,0x9c03b11e07e15e0,0x9b00b00b09b03b10,0xb13b11e0cb0cb0e0,0x1103df05b05b2e03,0xdf1101101017171e,0x13e0110117171272,0xe0df2d0df4e0df01,0x2df00112e0a22df4,0xe01001001016e00e,0xe0b9b2e0b9b1e0b1,0x3b0e10b0bcb0bcb0,0xb5b8b5b0e8b113b1,0xb9b0e19c19b18b8,0xe0b02e13e8b1e19e,0x1e11e8b5e0b8b03f,0xb3b0b9b1e0b1e8b,0xcb0bcb0e0b9b0b3b,0x9b13b13b19b10b0b,0xe18b8b5b8b5b0e8b,0xe17e0b00e18f3df0,0x8b03fe0b1e11e8b3,0x21e8b1e11e8b5e0b,0xb20b47b2ca0df29f,0xdf230fe42df27b40,0x3b23b3b4f2df6be2,0x4e2df3e2df2e2df6,0x2df230f30f5e2df4,0xf4f2e83df1f2dfce,0xf242427e2df6e2df,0xdf229f26f2df5f2d,0xf2df242426262e42,0x21b2df77f27f2df2,0x5e0df441b464241b,0xe2df28484b22df44,0xf2bdbdadf1df626d,0xfa02df23f2dfee2d,0xe0df44fe2dfab02d,0x4a4a636f60f2df65,0xe17b18b18b17b1e1,0xe1d0f911913b13b0,0x3df0e1cd2b11d0f0,0x1ff2df97e100e17b,0x99449944649402fe,0x699269492e41e141,0x4df2df2b661e1992,0xe91e14196969964,0x141e1e6f0e9ef2df,0xb19b1e142b42b3e,0xf1cb1cb0e19b10b1,0x9f3df0e1f0f2e1a1,0x1e1249202fe100e1,0x924f0f21e18482e4,0xe14a4a5e19292f0f,0xb1e19b10b10b19b1,0xe1d52df011cb1cbc,0x1011ed2df15b15b3,0x1e01e41e11e004fe,0x5e15e0203df01e1,0xab11ab10b0b6e11e,0xb3e1710b10b0e19b,0xe170e170e1418b18,0x4ab06fe13b0e13b4,0xb4ab4ab4ab3e12ab,0xb0e1223b43b4224a,0xe47406e4113b13,0x5e172724424421e1,0xb10b10b19b1e11e4,0x10b10b0e1abab119,0x170e1417b17b3e17,0x4fe1ab11ab3e170e,0x4ab4ab1e12ab3ab0,0x223b33b3224ab4ab,0xe4344113b13b0e1,0x3421e10344730443,0xe3b1e45e13232432,0xdf27b40b20b47b20,0xdf24bf2473df2be2,0xf0f23b372df3bc52,0x203df2f0f45b25b4,0xdf02f2f83df303df,0xb1e242420e2dffd2,0x3df24242372df3e3,0xe3b24bb23b2df240,0x484c22df44f0f441,0x87e3bbb2bb24e3b8,0x48b48b47b40e0484,0xdf0701010086e07b,0x45b4a41e010103f3,0x1087e01e45e0a45b,0x80abae01e4001070,0x40099f0ab0803df0,0xe0803b0e03b8e01e,0x41e087e03b0e03b8,0x100e170e173e12e0,0x106e170e173e170e,0x13b0e13b08fe1001,0x4db01e41e120021,0xdf21e187ab477ab4,0x23b0221e07020303,0x403b0e13bae13b02,0x176e1447744870db,0x173e170e100e170e,0x1001100e150e170e,0x201103e179e176e,0xab404db01e41e120,0x403df21e187ab373,0x503df7221e07020,0x13b8e13b73b0223b,0x47343870db403b0e,3604]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 32 [0x4c5d7ab0325149a8,0x7032514f1d703251,0x95141a703251444e,0x1a803285141a8021,0x25141a841d032514,0x50d77032511a7703,0x2554e14f98032514,0xf9703259b14f9803,0x3219514f98032614,0x14f987032514f980,0x7732514f97ab0325,0x251404d7703251f9,0x89d703251479d703,0x325162d47032514,0x514c470325101d47,0xd470325164e47032,0x325174e470325199,0x94e470325184e470,0x70325a4e14703251,0x5b4e1470325a9d14,50]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 734) (nx := stop_x_8) (decHints stop_P 2548 [0x9bab0b40b49b1eab,0x413f89890b00b084,0x545db00847b47b48,0xb140b0b7db181400,0x44ab1e2df87db0b0,0x890eab8ab6b004ab,0xb147db1404db01e4,0xeab99fab9ab0ab7d,0xb0abab48ab84ab80,0x4086b0abab3e0aba,0xb0603df826b1e080,0xab4ab93b83b02db3,0xab993bab99ab0ab0,0x448db44880db403b,0x3b13c0e03b10eab,0xcb0e09b00b00b09b,0xb05b0003df3e0cb0,0x171003b03b0e1005,0x1472df1101101017,0x92b90113e0101717,0xe0b03df00112e02b,0x43b12e0101001016,0xb40b49b43b15b45b,0xcd7cb4cb7cd49b40,0xb45b0e1d0f062df7,0x8f4af3df704f0f45,0x1cd1171714141071,0x7171411411572df1,0x6e0df2e491149474,0x44f0fa71176e0df4,0xf141f0f97a7af0f7,0x19b1e14a4a1919f0,0xe19b9b110b10b0b1,0x3b13b0e101cb1cb0,0x1000fe1011c0f1e1,0xe11e01e41e11e00e,0x5b1e05e15e0c0f01,0xa1f2e17b8b8b7b0e,0x13b2e13b13b3b0e1,0x4e17b8b8b7b3e13b,0xe1613df7e1513df,0x8b7b8b7b8b7b8b7b,0x8b7b8b7b7b8b7b7b,0x6a1f61e1a6a68b7b,0xdfa313dfa0e5ba1f,0xe1ab0e18d7e1cd1,0xc3df3e1a1f13b13b,0x3b1e1003e17e3df2,0xd11b82df0e13b13b,0x9e100e18c3df0e1e,0x12bbe1a13df713df,0x62bbb60e1813df3e,0x8b2b7b2b8b2b7b2b,0x640f2b41f2e2b1e1,0xd61e1bd2b26bdbb2,0x2f1bb6bb6eda62be,0xa2b5b2b5b2ba2b16,0xe12ba2ba1162fae1,0xe1a0f0e11d0e1ac3,0xd2df6e10c7e1a0f0,0xe10cbe10ad2df11a,0xb10c0c115b3e10c4,0xe41e1246b2115b15,0x87b48bdb7b484db2,0xdb20ca240c21e18b,0xf03df013df22a0f2,0xbda0fbda0f22bddb,0x5b4aa4aa4aa00fe1,0x10d0e1ec6e15b4aa,0x50e137e13d0e100e,0xe18ccd2df1100e1,0xd0e13d0e11d0e1ac,0xe17cf0c1e10c7e13,0x1e123328cf118cf5,0x7b38b37b484db2e4,0x320c3230c21e18b8,0xd3113df213df2232,0x800fe1bd3dbd322b,0xe15b4a35b3a84db4,0x3d3d13d3d11d1ac1,0xf10c010c7cf0c1e1,0xd2df8cbd2df09d2d,0xcac111dac1dac1dd,0xdac1dac1dac1d1e0,0xe3d3e0c3d113dac1,0x13df0c1e3d413df2,0xd5f1813df10c0c16,0xb3e0c153f1913df1,0x8c85ba0e15b0c0c5,0x80ba0b89ba5b80ca,0xfacb0cb07b0dfa9b,0x3b03b0003dfa7b0d,0xba5b8c11e0a82dfa,0xa1c008a00a1e8005,0xd13df0692dfa88c8,0xfa00a0a9f8e13df,0x2e0b0f80a88a800b,0x13dfa1e08c0a08ca,0x6e100a8c4e08ca0c,0xb0e19b411410b0b,0x1418b18b8e1010b1,0xe11e04e100afe101,0x5e05e45e1be03e43,0xe11e05e15e0401e1,0xf4119b10b10b19b1,0x8e16b10b10b0e103,0x1143e1311417b17b,0x23324e1823dfbe14,0xe1220303225e41e1,0x3448304430e43445,0xe132324323421e10,0xb47b000faaf21e45,0xdf2ce2df07b40b00,0xdf0952df2dcf0773,0x982df03b03b0203,0xdf0c0f45b05b4c0f,0x6002e2424223f5b2,0xdf223df023df4242,0x6b25b2df0aaf2923,0xdf44c0f446b00424,0xdf1e060020480d22,0xc0f40f13df802123,0xb18b17b1e10843e0,0xe1013b13b0e17b18,0xa62df93e15e3df83,0x5b15b2e13b13b0e1,0xe01e100afe1011a1,0xe41e141884488441,0xf13df8001e19e01,0xe141e15e01e1416e,0xe10d0e1ec3e11e03,0xdf0e10c8e100e100,0x2df5d2df11011da2,0xdf0e1823df0e14d,0xf3f8e100e100e149,0x11003e1792df0e1,0x4585001e41e12e,0x23df01e188458544,0xf423df2e05053e00,0x2fe12e0505323d,0x1448545880085450,0xb00b00b09b00e50e,0xb0ab2e00b00b0e09,0xd82e0807b07b2e0a,0xe5851e45e01e44,0x8447e08db1585140,0x52e087e0450e0484,0x7e0505623df80e05,0x805501005150e055,0xf03fe14054485458,0x2000fe13d2df6d2d,0x21e18332e41e1200,0xdf28b0df020223df,0x385e18b0df020523,0x2e1001001010143,0x8d2df2e0ea2df010,0x490df0112e07d2df,0x550e22df490dff3f,0x110442df55490df0,0xdf00552e0923df00,0x15101010e055a23,0x3f55b23df0550151,0x19b10b10b19b4e1f,0xe1fb0df1cb1cb0e,0xf15b15b2e13b13b,0xfee1015b15b0e1c,0x246b20e1c23df11c,0xc0f21e18482e41e1,0xdf2fb0df2c0f824,0xb19b1e148485e1fb,0x1cb1cb0e19b10b10,0xb15b2e13b13b0e10,0x13b13b0e1ca2df15,0x1e11e00e1002fe10,0xd23df01e11e01e4,0xb9b1e0b1e05e15e,0xbcb0bcb0e0b9b2e,0xe8b113b13b0e10b,0x19b0e18b8b5b8b5b,0x11e8b1e17e0b019b,0xb12e0b0e1f23df1,0x8b5e0b8b7e0b8b5e,0x13103c01e8b1e11e,0x1313100e10101013,0xb00b00b09b0e0100,0x13b11e0cb0cb0e09,0x5b05b0b13df0e03b,0x114e03b03b0e100,0xf7e0df4d0df7e0df,0x533df00112e0f22d,0xc32e0101001016e0,0xc837372e3838d4f0,0x9f8804df388c3838,0xf39b30b80b39b83e,0x8e0df3cb3cb38e0d,0x2df33b73b3a03df7,0x318035b85b38c8e6,0x77b0f8338035b85b,0x837378b0f8b0f2e8,0x71c7838388c3838c,0x88c875a1df7633df,0x5b00105b05b0108c,0x733df001e45e01e4,0xe09b00b00b09b3e0,0xe03b03b2e0cb0cb0,0x48e0c0f05b05b010,0xc0f02fe0c0f6e01e,0xfe13b15b13b15b10,0xe19b10b10b19b05,0xb15b0e1a1f1cb1cb,0x1bf3df0e1d0f1e15,0x2e2b1e162bbb600e,0xfa62bd0f61e182b8,0xba2ba7e1bb6bb6d0,0x5fe13b0e13b0e12,0xcb0e19b10b10b19b,0x2e13b13b0e101cb1,0x2e011c62df15b15b,0xe01c6b921df6b1e1,0x7e15e0b33df01e11,0x1ab17e0b11e0b1e0,0xb10b31311e8bab0e,0xb0b3b3b0b0b3b0b9,0xb0b0bcb0bcb0e0b9,0xe8b9bab3b13b19ba,0xab0ab8b8b5b8b5b0,0x3fe0bababd71df0e,0xab1ab1e8b5e0b8b0,0xe8b3007ce0b1e8b1,0xb2e0b9b0b0083003,0x70b0bcb0bcb0e0b9,0x42df33b03b0243df,0x8b8b5b8b5b0e8b9,0x3fe0b9b0189c39b,0xe8b1e01e8b5e0b8b,0xe0b942df010e0101,0xb1e01e8b0abab05,0xbcb0e0b9b2e0b9b,0x5b8b5b0e8b2e0bcb,0x3b03bab9bab8b8b,0xb8b5e0b000fe0b9b,0xb0ab0ab003e8b5e0,0x43dfab1ab1e0b1e8,0x1eab1e0babab1abe,0xb3b0b9b0b1e01e8b,0xe0b3b0bab9b0b3b0,0xb0bcb0bcb2e0babe,0xbab3bab3bab9bab0,0xb8b8b5b8b5b0e8b9,0xeab1e8b5e0b8b5e0,0x13b19b11e0b1e8b3,0x1e8b3e11e0b3b19b,0xe0b9b0e0b9b0b1e1,0xe8b2e0bcb0bcb05f,0xe1018b8b5b8b5b0,0xb5e0b8b4e0b1168f,0x1e8b1e1943df13e8,0xb009b19c09b11e0b,0x110111e8b1e11e0,0x5fe0b9b0e0b9b0b,0x13b1000b0bcb0bcb,0x8b5b8b5b0e8b003b,0x1e8b5e0b8b5e0b8b,0x3e8b1010]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 32 [0xb9d147032539d147,0x48032859b1480325,0x3262c147703259b1,0xd61470326da1470,0x6147021961460328,0x6147703261470328,0x147032591467a032,0x48032fb146703259,0x4d51470321944d51,0x8039c21951480324,0x2195148703219514,0x48033a2851483b03,0x3285148031ad2851,0x5147ab0328514870,0x6032d95147032d1d,0x325b514703d9514,0xd514770325b5148,0x147039c251470326,0x2d30c25148033a25,14]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 734) (nx := stop_x_8) (decHints stop_P 3240 [0x3b19b43b11e0b10b,0xf1132f111e0b9bab,0x9b0b71711e8b672d,0xbcb05fe0b9b0e0b,0x5b8b5b0e8b2e0bcb,0x8af4cf3df7048b8b,0x3e8b5e0b8b2e0b07,0xb0101e0b1e8b1919,0xe8b1e01e0b9b0109,0xb9b0b0e0b43df001,0xb0bcb05fe0b9b0e0,0xb003b03b0e00b0bc,0xe0b8b8b5b8b5b0e8,0x8b1e01e8b5e0b8b5,0x71712eab11ab111e,0xf1132f1137113711,0xb0e171717171772d,0x9bab0b99bab9ab7a,0xbab2babab11ab0b9,0x3b732f7dcabdcab2,0x8d0b7004932f73b7,0x75d1df4d1df4dc0b,0xb973b13b1970b00b,0x706b8d70e2b740f6,0x90b76b90797f6b8d,0xb740f6b71170b76b,0xf0bf976b76b32f72,0xe182b7b97b2b8995,0x110bf932f0e19190,0xe3110d112bfc2b7c,0x3313ac2e13313312,0x30e12e311823df11,0x9b384eb2e471141e,0x30b30b39b30b39b3,0xc0e31e170e30300e,0x3b43df01e30c0e3a,0x39b39b30315f5335,0xb00b39b59b30b50b,0xc43df8e3ac331130,0x714170b30b0e30b3,0x4eb4811331173171,0x6b20e17b0e37b383,0x2373df2be2df21b2,0xe2df2a42df26f1df,0xa22b21e3b2bcf22d,0xb7b26b2df2053df2,0x21b1b20b27b1b0b1,0xb1ba21df2b1b1e3b,0x1e3b81b81b032df2,0xff43df22e3bef1df,0x2df26f2293df153d,0xef1df3e3b912df81,0xba7e3bbb2bb20e3b,0xce2df01b26b22ba2,0x2df05f1df2673df2,0x2fe1df22ee2df2b4,0x2c53df0a2826002,0x1b8b404df0b1b7b0,0xdf20b07b7f1df7b,0x1b29e0df1b1b9e,0x2dfa1bae0df81b1b,0xf050f63f201b8013,0xb03b3bf53df0f43d,0xa302df2bf102df03,0x2df050f50f702df,0x3df0e06002be0dff,0x63f2063dfe53dfd5,0xdfa0b53dfaf02df0,0x4b26b20acc3e0ae0,0x219f26f2df5f2df2,0x62752df30f2752df,0xa0df824bda0df262,0x4b28b2df2973df2d,0xb27b4b0b4b7b224b,0xda0df4b4bbb664b0,0x284b84b232df4b4b,0xdf4b626219fca0df,0xf24b24b2aa0dfaa0,0x3e1df63b23b6273d,0xf2cb4b5b25b4bcb2,0xbf7f2393df4b573d,0x4b6873dfbb4e1df4,0x84b86bb6bb6da0df,0xffe2df7b8b8b7b4b,0xdf152df1f1df873d,0x2df2d1dfb73dfdf2,0xc73dff13df1e3b36,0x8b7b8b7b9b2dfbbf,0x7b3b0b8b7b0b8b7b,0x3b3b8b7b8b7b1e3b,0xf1df2e3bcb3b3bcb,0xdf4cfd73dfb53dff,0x73dfa73df0e5b012,0x40f2b1e3bf6fdafe,0xdfbbbb0f2df2b40f,0xdff73df203df0252,0x62df0ccfec1df783,0x2b2bed872df2e3bd,0xbb2b0b8f083df0ed,0x7b2b0b2b7b020f2b,0xb2bed2b2b1e3b0b0,0xdf002b40f0332df2,0xd1dfbb883dfbbf43,0x9fbb04e3b9f1df06,0x5b2bed03bd6f3b0f,0x3bd6fae3bed2b5b0,0x1dacac1d0ed2b03b,0xf973df7f2df2f2df,0xdf852df452df3f1d,0x3e0c972df3c3c403,0xf923df223df023df,0x3f8bf1bf8bf35fa4,0x3c1dac1dac1d1bf2,0xc1d432df2e0cac3c,0xb1d0bac7b1dac1da,0xdf3c3c053df0bac7,0x93dfc53df0e9c002,0x463df112dff81df0,0xf963dfa63df363df,0xf43f52f393df193d,0xdf712df412df512d,0xdf1e0cc73df0c612,0xf583df3cfcf3c083,0x3c81f82f3b3c483d,0x4f5b0e0c5b4e0c3b,0xdf980df4b35f00fa,0xdf4b4b3f2df4b980,0x4babfbb5d5dbb552,0xf093df123dfabf4b,0xdf133dfbb2df271d,0xf33f4b393df4b033,0x20f2e4bdc2dfec2d,0xf4b4babf4b4bbb4b,0xdf4b980df4b532d,0x4b7b4b0b4b7b4b98,0xa0df4b4bbb4bbb0b,0xe53dfd53df7a0df7,0x5bf4be5fa2f063df,0x73dfbb5bfbe0df4b,0xbb5dbbbbabf4b4bd,0xf4b3b4b683dfbb5d,0xbf4babfabf3bbb42,0x4b5b4bcb4b4babfa,0xfe5f50fa2f5b4bcb,0xc90fb12dfc43df90,0xc3c503dfa52df0e9,0xf6d6d113dfa72df3,0xdf55f9c323df992d,0xdf90f993df90fcb2,0xf022df3c3c90fd12,0xf90f632df90f6d90,0x53dff32df90f3a3d,0xf563df8f1df3c3c3,0x2df402df6d6d963d,0xa93df9c2cf9c9c50,0x1df3cc93df3c6d3c,0x6de8f6df93df3c9a,0xe39c33c12df390f,0xdf213df3737b52df,0x23df4a2df36d3413,0x3baf5a23df523df4,0x8c2dfcb2df38c2df,0xf7790fe12df3390f,0x32df90f6d90f122d,0xf90f042df5590f7,0x642df90f54a3df59,0xdf663df3737542df,0x559c602df36d3a63,0x6d7b93dfcb9c9c33,0x5e93df7755d93df7,0x550a3df3c792f53c,0x56d51a3df2a3df6d,0xbbaf55f56d6ddbf,0x2df91f91f603df5e,0xaa3df623df1e8bc7,0x90df2e0bdb2dfeaf,0xe0b8b7e0b8b5e0bf,0x1df91f9a3df1e8b5,0x12e01e91e8b91fba,0xe0998980e9001080,0x8b07b6e01e2ba2b1,0x5e98b07b07b08b0,0xb0e03b4e01e91e09,0xd98e0a73df2bbe03,0x1e060f2b00fd0e0f,0x97e0ca3df092e09,0x4e3df012e098897e,0x9b6e0a2b2ba3e010,0xb09b09b00b00b0,0xe0cb4e02b92b91e,0x1ce0edae0ed2e0cb,0xf2df911a717a1717,0xe191962df93711f,0x7117513dfa119979,0x989898997797171a,0x7b78b77b99811898,0x78989892b92b98b8,0x53df8a7711737893,0xf88a3b83b7a73b74,0x897a7a8782b7b73d,0x896e3df2c894e11c,0x5b73b15b7ed1df2c,0x8a191911898113b1,0x3b15b5b115b73b3b,0xa2ba07889b3df708,0x113c7103c171712b,0x613df0c3e1371137,0x82e0110110c7117,0x3cec80d8ec80d880,0x1d01d802e83c111d,0x3c88b87b78b77b,0xdf0c3c80110e03c8,0xfa71e00c00c80c73,0xb0a73b0a93dfb93d,0xe10c0c1c3b3c3,0xb3df98005858b3df,0x3df59b3df7fa3df0,0x1df0e1dfc1f597df,0xc111e1df2e1dffd,0x73b1971010110c1c,0x4b3dfa8080c03b19,0xc5b0ca75b73b3df,0xdf9a00a98890e15b,0xd1df2c6e3df2cef2,0x13dfa9009662df93,0x88b3df0aad2b2b3,0xd2df12c9b3df2c18,0xf96bf99009fc2df0,0x6bf939f96bf939,0x7b909802b92b995d,0x9005d98b87b98b2c,0xe73dfad5da3e05d,0xa3b0aa1e0ad0ad2b,0xdf091e0adad93b0a,0xd9ad5e054f599ca3,0x93b05b9090090e0a,0xb3ba0aa2ba03b05b,0x71710e95b03b05b2,0x11e0110011001001,0x882df0d72df11010,0xa2df717713df10e0,0xdf08e3df6e010015,0x78d7ab90110e0280,0x2b92b98d322dfab,0x53df753df0e011ae,0x3df03b03b0e03b08,0xe012f0e01e18e0f7,0xb03b1000e18d1df0,0x10103b131fa7f003,0xc3df0c3df110e00e,0x3b08c1df70e2b71,0xab99ab1e03b0e10,0xb0ab0e0808e3df4e,0x1e2b99198d91990a,0xb00abab0ab0ab1e0,0xeab0ab0b00b0aba,0xab99ab2b9ab1e0,0xbab00b0e00b2e0ab,0xe02b03b0e03b1e0a,0x8b08b0e09b0eab8,0xab003bab000eab2b,0xbab0e00eab0ab03b,0x3b02b0e92b0e9a,0x171711e03b0eab,0x1101100113011001,0xdf717813df1e72df,0xd0ec9e0110116a2,0xdf59f6a0df0110e0,0x59c3df50832df6a0,0xfab58d5ab6a0df00,0x3df00116e08d742d,0xfd93df1e0553e008,0x53b03b0053b5c93d,0x19d1df0e00c0e00e,0x100110e50e10104e,0x3b131f5053b53b,0x4c3df5c3df0f8f55,0xb0e12b59f24f52b5,0x9e3df4e0abdcdca,0xff72df0ab0ab0e08,0x9c3df5040f2b2b41,0xf41f158d5141f005,0xb09bab0ab0abbc2d,0xab0b00b09bab0b09,0x4fab8d2bab00eab0,0xb5e0abab0abab2b1,0x40f00abab00b0e00,0x59a3df8d0e0552e0,0xe00e53b03b0053b,0xb0ab04eab807b07b,0xb00abab5591f50ea,0xffc05503bab053ba,0xeab2b2b8d52b540,0xdfa19a00a91c40f9,0x60f09e62df91aae3,0xdf0a2b2ba082df90,0xb99b9900901cbc3,0x2b92b990090b99b9,0xf9cb060f90940f0,0xed02b0eda1e0cb06,0xb95b0e0fd65f91e0,0xb05b95ba3b0ed2b5,0xf060f00ed090ed93,0x13b8e10a2b00da1d,0xb19b16006de13b0e,0xdf2e172f10b19b10,0x91d3df02b92b9222,0xf1cb0e1cb110f10,0x60283df610f2e11,0xb1ea3df1e11e010f,0xb13c0e13b0e15b15,0xe1d2f0e11b3df13,0x11ea1df0e1cb3df,0x172f1d43df101c2b,0xdf1d2f2e111f110f,0xfeb2df14d3df1e92,0x1172f11f10f10f11,0xdf72fd2f72ff12df,0xdf72f5d3df72f932,0xdf11f10f1111f142,0xf11f10f11f10f383,0xda3df10f11f10f11,0xf1f5f1cb3df1d2f1,0x1d2f9b1dfd2f2d3d,0x3b13c73b17101717,0x171182df113c1100,0x70b79b9900901717,0x2b92b991190b99b,0x3c7cb03c709ad3df,0xb0483dfbb0110cb0,0xdf93c84f71e03c02,0x7d1df75b95b7fa3,0x1019193b0e13c73b,0xb1df2b01fa1df03c,0x331173107131310b,0x913df13113110011,0x70072e0110117313,0xb0df7117ec2e70d7,0xa32df6b0df380df6,0x842df77575970550,0x3df70110e0770077,0x3df7730550707058,0xf70e53c7007505e9,0x15500770c0e70b3d,0xe10e51017173b4e,0x705501184f5753c5,0xb0e12b775759d3df,0xfbe3dfcd3df195e0,0x1fab9f62df91ac1d,0xdf01e8b282df9ab9,0xe0b9b2e0b05cfdd3,0xb0e0bcb01fe0b9b0,0xb0e8b8e0b8b2e0bc,0xb14f3b08b8b5b8b5,0xab03e8b3bab9bab9,0x11e8bab0b1df091f,0x2f122f31322f1313,0x962dfd0f322f0e12,0x313189f311389f11,0xb39b881122f8338,0xf8ce0df1e80b89b3,0x3df22f331178ce0d,0xb322f3cb3653df55,0x89f38389f8cb22fc,0x3b15b33b15b73838,0x2f8122f122f11c18,0x83b15b115b33b3b2,0x8034b1df8df3df30,0x103c1313189f889f,0xf10e03c0e13c13c3,0x13017a2df313a13d,0xdf3c113c3c003c00,0x422df9b30b39b280,0xf280df12f280df0b,0x280df9e3df0b32d,0x53df953df3c30110,0x3ccb3ccb03c3cb0a,0xc71e03c03c0783df,0x13c13c3b13c33b13,0xb33e3df2e3df1010,0x33b09c1df35b12f5,0xcb1df12f03b0e19c,0xa88aa1e08ce01e80,0x80604df0802fe0a,0xb87b8a88a003c1df,0xf83e08ee08b87b88,0xe01800814fe0493d,0x3e0805b8aa5b8aa0,95608923]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 18 [0xe251477030c25148,0x147034a2514703c4,0x7035a25148035a25,0x3251470e2d325147,0x47d4e032514734d0,0xb0325147d3d03251,0x25147d0d03251474,0x8ab7032514841d03,0x325147c9d7032514,0xc254703252a463b0,0x5c3254605c30]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 734) (nx := stop_x_8) (decHints stop_P 1613 [0x1e01030e018e01e8,0xde0850e00c0e80c8,0xd00d0704df0ec,0xb57bfb01d55001e8,0x52e00cae08b87b58,0x5f93df0a3df0e05,0xe0553e010e015e05,0x1df2e00e50e05051,0xb5a8000e50c52d7c,0x2b882b8055bfba55,0xba00104f3df016e0,0x9b00b09bae0a2b2,0xcb0e0cb8e01e2b0b,0x9e05b0e05b8e0fd0,0xe05b03b03b05b0fd,0x15b43e1a18141413,0xde3df14114115b41,0xb48114a484fb2df1,0xdf9b40b504df0b49,0x44b21df40b49b2c1,0x4acfaa11a848442d,0xf2dacfacbaacf4cb,0xaacfa2da2d44983d,0x1df43b1ea3dfaacf,0xf13c3df141a3b16c,0xb40ca2d45ba1e109,0xa1e84db1dfa2d4a5,0xb80c85ba1caa8a88,0xc8f92dfa80c8a0a5,0x8aa1da88a0c2df80,0xc8a0ba9b80b89ba,0x2ea81d81dc32dfa8,0xacba963df763df7d,0xc0ea0cacb7dcba7d,0x3bafa3dfa7da7da0,0xa3b3dfa3ba4c1dfa,0xa2b1dfa4c3dfa0ca,0xc1a0c0c5ba0ca5fa,0xceb1dfa0c0ca5b0,0x37377d0e37d33838,0x92df0318330c0c18,0xa2df0c338330c800,0x9c2df385b23df888,0xb83389c2df0c2df3,0xec80d8ec80d8877f,0x855fbd32df880c88,0x83737881d5851dfb,0xd803a63df863df7d,0x80c3830c89c7d037,0x51a3df2a3dfa3355,0x70b3df80e7d3a57d,0x4b3df8175c1df1c1,0xf77555c3df70c1c7,0x80e5a794f5a59d3d,0x5b0c0cfb0fb10e50,0xf5a50c50c5fb1e58,0xdf33830e850cfba5,0x83007890df300890,0x800832e00c3830c,0xb30b39b3e8001d80,0x800c82e01d800b89,0xdf593df890df30c0,0xfcb0890df3cb0693,0xf701c081e0cb890d,0x3b0fb1df33b0bb3d,0x5b80c35b30c81e0,0xb5b0189c35b0080c,0xf115111e8b1e15e0,0x2df9b19c59b12c2d,0xb8b5e0b0d2e0b02c,0xb4e0b9b0e0b9b5e0,0xe8bcb0e0bcb8e0b8,0xdfec3df1516c3df1,0xe8b3b168f53b1dc3,0xeab8e0b5b0e8b5b6,0xeab1ab05501e8b1,0x9b01fe0bac2dfab1,0x2e0b3b0b9b0b3b0b,0x8bcb0e0bcb8e0b8b,0x9bab3bab9b4eab1e,0x5b0e8b5b4e8b3bab,0x3b0e13b07fe10e0b,0x6bd90df6b1e16006,0x19b10b19b105501c,0xf060d83df61e10b,0xb0e1cb110f105501,0x111f5e1ac3df3e1c,0x3df1055013b0e13b,0xe413c15b0e15b1ce,0x482df49cf4cc4cc2,0xf3c2df5ef3df52e4,0xc45b4155b5145c2d,0x680df4680df4cc4c,0xb59b4680df552e4,0xe3fcce3fcc0b49b5,0x3f55cc2dcc442dcc,0xbcce3f5cb5e3fcce,0xcf557c3df2d442dc,0xf53b5fc3df0d3df9,0x42d552d2d3b9cf18,0x3f0c55b4155b52d4,0x17172e171017171b,0x3b19c53b101151,0xc0df3c113c3c003c,0xe32df0c0df790df0,0xb50b59b0c0df0550,0xdf3c01100b242df9,0x3c705503c03c0f83,0x13c13ccb03c5cb5,0x3c53b13c713c513c,0xe3df0f3df05503b1,0x15b790df38f55b5f,0x1a0f1a0f11d1ac1e,0xc2df115110c10c2e,0x4c2df5b19c55b14,0xcac111dac1dac1d,0x50b59b1dac551d1e,0xca0f11a0f0bac9b,0x93df0ea0f55a0f3e,0xa0fa0f5cb5793df8,0x3df10c10ccba0fcb,0x17d3df8d3df1518c,0xc550c0c3b1c4f53b,0xe15b0c0c55b51e0,0xeb00ecdbebdbebdb,0xdbebacdbeb00dbec,0xdf515503e585aceb,0x8cc2df53510e5f23,0xec88ec8000dfb800,0x59b59b3e50d580d8,0xe05050b50b59b50b,0xdf582e5ec080ac81,0xc50b50b0e50b53a3,0x89c502e5aa3df5e,0xd3df2e59c3df50fb,0x5dd3df5ab0e5ab5a,0xb0e57b582e510e51,0x9b9b5e50c2e5ac57,0x9b550b0b150b0b55,0x33e5351e3acce39b,0x81e71e3cc2df5355,0x50b0e50d50d2e51e,0xe51e3ac2e350d50b,0xb0e50b54a3df532,0x502e5ba3df5350b5,0x57572e572e51e79c,0xb0e58b582e510e51,0x515f3e50c2e5ac58,0x6bf39f39f6bf9b0e,0x1ead5d005d5d005d,0xdf3df51233df0550,0x5d1d2df2d2df15,0x5501ead5d005d5d,0xb39f9b50b59b6bf,0x550ad0ad0adad1e0,0xadcb05d5cb55d5d0,0x5bad05d555d00ad0,0xad55ad03b05b53b5,0xd55b03b55b53bad0,0xd3f703df5e0b54ff,0x8b7b7b8b682dfd3f,0x2dffaf304df723df,0x8b5e0b8b03fe0b6c,0xdfd3f104df8b7b7b,0xe07b8b7b8bd3f3b1,0x8b001c1df0604df8,0xe00b8e02e8b7b7b,0xe05e8b7b7b8b8b0b,0x8b1e02e8b7b7b8b9,0xb8b0e7b9b0e7b8b0,0x7b7b08b8b0e7b8b7,0x3df1e0b7b7b8b8b,0x8b7b7b8b782df008,0xa71df704df01e0b,0x7b7b8bbe0b8b2e0b,0xb8b1e0b1e01e0b8b,0x1e0b7b8b7]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 242 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := decS stop_W 20 [0x2514997032514497,0x470d70325148a703,0x703251421d703251,0x251431d703251439,0x14797032514a9703,0x9a70325142970325,0x70325141a7032514,0x3259b147032514f9,0x3219514703261460,0xc25147032851470,0x3251477032514703,2736]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 242) (nx := stop_x_9) (decHints stop_P 1556 [0x10ba5f9b104f24f1,0xcb00f00f19b03f0b,0xcf174f100f00fcb1,0x2df38f13b13b3b0,0xb15b2d31f1502df4,0xc76f02fe02df2cf5,0xf00f103f1b3f19,0xd341df2e100f00f1,0xf02f24f1d7f16f12,0x1e00fdbfb7fc7f76,0x3f2d03f94f1103f,0xfb4f03f18f03fc4f,0xf66f00f00f1100,0xf5f1d4f12d156f5e,0x4f92f2d84f2df4f1,0xdf052f42f1e1df07,0xb33f0b09b95ffd1,0xe3bcb3bcb0e3b9b0,0xd5b064f1af3b83f0,0x95f0e3bd02df05bf,0x73f5e3b95f67f57f,0xb0f5f3cf034ffdfd,0xf048f95ffd95f5e3,0xe3b3af2e3b095f5a,0xf087ffd02e3b83fa,0xd1f2e1df6af31fa7,0xb9b7bed1dfa3f81f,0xe50f9b7b0b8b0b8,0x28f50f50fcb50fcb,0xa8f3b60f3b60f64f,0x7b1e5bb5f5b302df,0xf58f1e50f7b8b8b,0x7f93f1e5b05f60f6,0xb8b7b8b7b44f84f7,0xb8b7b1e5b8b7b8b7,0xe50f3e5b1e50f8b7,0xf87f60ff1f1e5b1,0xb1e9b2e5bb5f5b6,0x2e0bcb0bcb0e0b9b,0xe0bae1df0b3b0b3b,0xf0e0b8b0b5b0b5b0,0xb0e9bbe1df0e0b5b,0x7b8b1e11e0b0e9b0,0xb71df1d71df18b7b,0x4e9b0b9b9b0b6e9b,0x7b7b8b5e0b8b2e0b,0x8b7b8b167f1e9f8b,0x1df0e0bdcf0e0b7b,0x3bcb0e3b9b3b9b1c,0x5b0e0b0e9b3b3bcb,0x12df0e0b8b0b5b0b,0xb1e9b9e1df0e0b3,0xaf8b7b7b8b5e3b9b,0x3b2e9b68f94f78f8,0x9b9b0b5e9b3b0e9b,0xde3b8b2e3b0e9b0b,0xb7b0e0b7b8b7b8b,0xcb0e0b9b5b9b7b0e,0xb3b0b3b2e0bcb0b,0xe0b7b0e0b0e9b7b,0x51f15f1e0b1e9b7b,0xebf26f1e5b88f51f,0xe9b0b6e9b97fc4f,0x5b0b5b1e0b4e9b5b,0xf1e5b1e0b2e5b0af,0xb1e5b51f48f51fe7,0xc1df0e0b7e1df0e0,0xb0bcb0e0b9b0b9b0,0x1df0b3b0b3b2e0bc,0x8b0b5b0b5b0e0b8e,0xfbf004af1e0b4e9b,0xb4f2af08b7b7b8b,0x8b2e0b0e9b0bce9b,0xb1e08b7b7b8b5e0b,0x9b13f0e3b7b8b7b8,0xe3b9b10ba71df0b1,0x3b65f0e3bcb3bcb0,0xf15bd0f5b1a2ff9f,0x412df1f7fe5f4e1d,0xf154f14bf152f43f,0xf12e3b65f2e3b13,0xe3bdaf1a6f106f1d,0x13f88f13fd0f13f5,0xc5f2e3bfbf13f98f,0xf25f1e3bc8fae3b,0xb9b7b0e5bd0f05fd,0xb8bb12df0baa1df8,0xb0e30f9b9b62f7b0,0x81df30f30fcb30fc,0xf08f3bcd3bcda2fe,0x2f96f5b46f5bec1d,0xf81f53f512dffcfc,0xf7b8b8b7b3e1df0b,0x5b06fcdcdd5f1e30,0xa1df5a1df2e5b46f,0xb36fd7f16fba1df9,0xb8b7b8b7b8b7b8b7,0x1e30f8b7b8b7b1e5,0xd6f1e5b1e30f3e5b,0x8fe8f1e5bcd34fcd,0xb00b2b1df9b09cf,0xf0cb0cb023f09b4d,0x1df03b03b0f7f023,0x1df5b05b8cc2f0dc,0x4d04f09f05d1df0b,0x23f4db71df3b1df,0xdfdaf00ea1df23f0,0x8f09f036f8c8cfa1,0x23fdbfb7fc7ff8fe,0x8c4d68f004d23f00,0x2e04d7b1df097f4d,0x23f023f04b1df23f,0x4f8c3e08c03bf1e0,0xb6c1df9b10e3b04,0x3bcb0e3b9b99f0b1,0xc1df13b65f0e3bcb,0xdfcb1df5b15bf0f4,0xdfac1df5c1df1db1,0xb1dfeb1df74f1612,0xf7e3b99f17c1df1f,0xbc1df1d5f1f0f165,0xf0f99f5e3bea1df1,0x9fcc1df99f15f99f,0xe3b8c1df2e3b4af9,0xbf0f58ff0f9c1dfd,0xb0b8b0b8b9b7b0e5,0xdbdcb1cbbdbd19b7,0xaf13b13b14c1df1b,0xd1dfccf15b46f5b7,0xfab1df31f1712df2,0x1bd17b8b8b7bbb1d,0x1df146f3e5b1e1bd,0x1df341df14d1df3d,0x7b8b7b8b7b8b7bfa,0xbd8b7b8b7b1e5b8b,0xdf5b1ebd3e5bbd11,0x73f11d1df1e5b0d1,0xf9b100f24f11e5b1,0xf19b27f0b10b6d1d,0x1df104f0cb1cb004,0xccf1c3f13b13b15c,0x1dfca1df5b15bc0f,0x17d1df123f09f0da,0x1c0f2e104f10127f,0xfcd1dfad1df5a1df,0xf0004f09f024f1f6,0xc0f27f8af1127f04,0x10027fe6f026f27f,0xf004f08d1df04f01,0x1c0f19d1df1e004,0xb1e9b093fc0f0101,0x2f7c1df1e0b2e9b0,0xf8b7b7b8b54f32f3,0xb1dfb3ffe1df7d1d,0xb0e0bde9b0b9b9b3,0xbce1df0e0bcb0bc,0x5b0b8b0e0b3b0b3b,0xf0e0b29f0e0b5b0b,0x7b8b5e0b8b4e0b86,0x32f57f32fbcf8b7b,0x7b8b8b7b7b8b7b8b,0x4cfeaf2f1df2c1df,0x1e5bc5f3b3b8c1df,0x1df66f5f1df8d1df,0x3b3b7b8b7b8b7b4b,0xb7b8b7b0af2e5b8b,0xecb5cf3b3b0f1df8,0xaf1cf6f1df1f1df0,0xb19f1e5b3f1df5bf,0x8b8b7b1e5b3b3af3,0x4c1df3c1df1e3b7b,0x1dfa4f902dfcf1df,0x5b1e3ba2ff81df27,0xdf9d1df1e5b0d1df,0xb7b1e3b3bf56fdf1,0xb3b0b8b9b7b0b8b9,0xb7b8b7b1e5b1e3b7,0xe3bcb0e3bcb0e3b8,0x2e5b3f1df5b3b5b1,0xf1df5b3b1e5b1e3b,0xfd9f49fef1df07fa,0x2e3b3e5bbaf55f64,0x14fe9fbcf14f1e5b,0xfff1df5c1df01e3b,0xf7f0071df45fa02d,0xeded1d1dfc8f2e3b,0xe3b0d4f102df0d6f,0x9b14f0b002df9b01,0xf14fed14f1e3b0b0,0xcb0e3b014f2bf0e7,0xe3b19f2e3bcb0e3b,0xb05bed07f03b83f6,0x3b83f8e3bcaf35f5,0xb8b8b7b0f1fed03b,0x9c1df9bf009bf7,0x12dfb02dfccf025f,0x1e5bc2f0aafa9f1,0xb7b8b7b0f4fc02df,0xb8b9b7b8b7b8b7b8,0xf9b7bd12dfc12df0,0x8b7b1e5b0b8b9bbb,0xbf0cb09bf2e08b7b,0xb007f2e03e5bcb09,0xb1e01e5b3b0b8f03,0xd5b5bb5f5e5bb5f5,0xe9c0dd71dffe1df0,0x1dfa6f3c3cbc1df3,0x9a1df0c0c4d1df3d,0xfcd1dfad1dfba1df,0x8ff8fe8f76f02ff6,0xd3c0d1e9cf8f23fe,0xf0debf0d0c0d78f0,0x2df9b0d2af0d812d,0xe9c0b63f9b0d0b91,0xf8f1df7e9c5f1df2,0x9ccb0e9ccb9c7f1d,0x2df3c0c0cdf1dfcb,0xdf702df3c3cf3c10,0xb3c52fc1f3b3c602,0x2df0c77f0cc02df3,0x1f82f5b0cf02df01,0x9b76f00f02f5b0c8,0x1f91fcc1df1e0b1e,0xfe6f8b7b7b8b98f9,0xdf0b7b1df18f812d,0x6e9b9b1df2e0b0e1,0x9b0b6e9b0b9b9b0b,0xf1df8e0b8b3e0b9b,0xbcb0bcb0e0bcb0b9,0x5af91f2bf8b7b7b8,0xb3b0b802df0b91f,0x8b0b7b8b7b8b3b0e,0xe9b5b0e0b5b0b]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 20 = stop_d_10.length := by decide +kernel
def stop_d_11 : List (List Nat) := decS stop_W 1 [3297606]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 20) (nx := stop_x_10) (decHints stop_P 49 [0x4f1ecb9b52ff5f9b,0xf5b5ba7f81f3b3b7,0xcb92f33f16f31f82,0xb5b9bc1f9b3b9b1e,0xcb53f9bd7f9bd1f9,0x5b5b94f5ecb84f2e,0xbb4f3b42f3bc4f3b,5981173]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 12655339255444607317
def wit : Circuit := ⟨[⟨.or, [1,4]⟩, ⟨.or, [1,5]⟩, ⟨.and, [2,4]⟩, ⟨.or, [0,5]⟩, ⟨.not, [8]⟩, ⟨.and, [3,6]⟩, ⟨.and, [5,11]⟩, ⟨.or, [9,11]⟩, ⟨.or, [8,12]⟩, ⟨.or, [0,10]⟩, ⟨.and, [7,15]⟩, ⟨.and, [14,16]⟩, ⟨.not, [13]⟩, ⟨.or, [17,18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 10) (p2 := 42) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127874__k14

theorem PEqualNP.Outside.V_meta_127874__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127874__k14.upper, PEqualNP.Outside.V_meta_127874__k14.lower⟩
