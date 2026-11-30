import OMAReductions.R_oeis_a131615_R1

-- Credit: @1ptqc-KD-97bsBG-pVJG
/-! # Checking for a decimal seven in powers of three

Adapted from the decimal-nine verifier for OEIS A131613.R1.H1
(https://github.com/lefttosolve2/open-math-agents/pull/142552).
A decimal digit is seven exactly when its low three bits are all set. The
sweep intersects those three bit positions with the unit mask of each nibble.

Each lane packs the trailing decimal digits of one power into four-bit fields.
The sweep advances even and odd exponents from separate seeds, multiplying by
nine at each step. For a digit `d` and incoming carry `c` between zero and eight,
`(15*d+c)/16` and `(9*d+c)/10` give the same quotient. Correcting the low
nibble gives the decimal remainder, and a guard nibble separates adjacent lanes.
The guard records whether at least one digit in its lane is seven.
-/

namespace SevenDigits

theorem split_and (v u : ℕ) :
    v &&& (16*u+1) = 16*((v>>>4) &&& u)+v%2 := by
  let t := v &&& (16*u+1)
  have hi : t / 16 = (v>>>4) &&& u := by
    have sh : t >>> 4 = t / 16 := Nat.shiftRight_eq_div_pow t 4
    rw [←sh]
    change (v &&& (16*u+1)) >>> 4 = _
    rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow (16*u+1)]
    congr 1
    omega
  have low : t % 16 = v%2 := by
    change (v &&& (16*u+1)) % 2^4 = _
    rw [Nat.and_mod_two_pow]
    have e : (16*u+1)%2^4=1 := by omega
    rw [e,Nat.and_one_is_mod]
    omega
  have join := Nat.mod_add_div t 16
  change t = _
  omega

def ones : ℕ → ℕ
  | 0 => 0
  | d+1 => 16*ones d+1

def encode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, a => 16*encode d (a/10)+a%10

theorem encode_lt (d a : ℕ) : encode d a < 16^d := by
  induction d generalizing a with
  | zero => simp [encode]
  | succ d ih =>
    have := ih (a/10)
    simp only [encode,pow_succ]
    omega

def lane (d : ℕ) := 16^(d+1)

private theorem shift_s (n A a : ℕ) (ha : a<2^n) : (2^n*A+a)>>>n=A := by
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity : 0<2^n),
    Nat.div_eq_of_lt ha,Nat.add_zero]

theorem and_split (n A B a b : ℕ) (ha:a<2^n) (hb:b<2^n) :
    (2^n*A+a) &&& (2^n*B+b) = 2^n*(A &&& B)+(a &&& b) := by
  let t := (2^n*A+a) &&& (2^n*B+b)
  have hi : t / 2^n = A &&& B := by
    rw [←Nat.shiftRight_eq_div_pow]
    dsimp only [t]
    rw [Nat.shiftRight_and_distrib,shift_s _ _ _ ha,shift_s _ _ _ hb]
  have lo : t % 2^n = a &&& b := by
    dsimp only [t]
    rw [Nat.and_mod_two_pow]
    simp [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  have h := Nat.mod_add_div t (2^n)
  rw [hi,lo,add_comm] at h
  exact h.symm

theorem encode_mod (d a : ℕ) : encode d (a%(10^d)) = encode d a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    have h1 : (a%10^(d+1))/10 = (a/10)%(10^d) := by
      rw [pow_succ,Nat.mul_comm (10^d), Nat.mod_mul_right_div_self]
    have h2 : a%10^(d+1)%10=a%10 := Nat.mod_mod_of_dvd _ (by rw [pow_succ]; exact dvd_mul_left ..)
    simp only [encode,h1,h2,ih]

theorem encode_small (d a : ℕ) (ha : a < 10^d) : encode (d+1) a = encode d a := by
  induction d generalizing a with
  | zero =>
    have za : a=0 := by simpa using ha
    subst a
    rfl
  | succ d ih =>
    have lt : a/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change 16*encode (d+1) (a/10) + a%10 = 16*encode d (a/10) + a%10
    rw [ih _ lt]

theorem encode_low (d a : ℕ) : encode (d+1) a % 16^d = encode d a := by
  induction d generalizing a with
  | zero => simp [encode]; omega
  | succ d ih =>
    change (16*encode (d+1) (a/10) + a%10) % 16^(d+1) = 16*encode d (a/10) + a%10
    have lt : a%10<16 := by omega
    have mod : (a%10)%16=a%10 := Nat.mod_eq_of_lt lt
    have div : (a%10)/16=0 := Nat.div_eq_of_lt lt
    let w := encode (d+1) (a/10)
    have lo : (16*w+a%10)%16=a%10 := by omega
    have hi : (16*w+a%10)/16=w := by omega
    rw [pow_succ,Nat.mul_comm (16^d),Nat.mod_mul,lo,hi]
    change a%10+16*(encode (d+1) (a/10)%16^d)=_
    rw [ih]
    omega

def hits (u x : ℕ) : ℕ := (x &&& (x>>>2) &&& (x>>>1)) &&& u

def marks : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => 16*marks d (x/10)+(if x%10=7 then 1 else 0)

theorem hits_cons (u A b : ℕ) (hb : b<10) :
    hits (16*u+1) (16*A+b) = 16*hits u A + if b=7 then 1 else 0 := by
  let x := 16*A+b
  let v := 16*u+1
  have x4 : x>>>4=A := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have v4 : v>>>4=u := by rw [Nat.shiftRight_eq_div_pow]; dsimp [v]; omega
  have shift (s : ℕ) : (x>>>s)>>>4=A>>>s := by
    rw [←x4, ←Nat.shiftRight_add, ←Nat.shiftRight_add, Nat.add_comm s 4]
  have hi : hits v x / 16 = hits u A := by
    change hits v x / 2^4 = _
    rw [←Nat.shiftRight_eq_div_pow]
    simp only [hits, Nat.shiftRight_and_distrib, x4, v4, shift]
  have low : hits v x % 16 = if b=7 then 1 else 0 := by
    dsimp only [hits, v]
    rw [split_and]
    change (16*_+_) % 2^4 = _
    have peel (n w : ℕ) (hw : w<2) : (16*n+w)%2^4=w := by omega
    rw [peel _ _ (Nat.mod_lt _ (by decide))]
    change (_ &&& _ &&& _) % 2^1 = _
    simp only [Nat.and_mod_two_pow]
    change x%2 &&& (x>>>2)%2 &&& (x>>>1)%2 = _
    rw [show x%2=b%2 by dsimp [x]; omega,
      show (x>>>2)%2=(b/4)%2 by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega,
      show (x>>>1)%2=(b/2)%2 by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega]
    interval_cases b <;> decide
  have join := Nat.mod_add_div (hits v x) 16
  rw [hi,low,add_comm] at join
  exact join.symm

theorem hits_chunk (d u A a : ℕ) :
    hits (16^d*u+ones d) (16^d*A+encode d a) = 16^d*hits u A+marks d a := by
  induction d generalizing a with
  | zero => simp [ones,encode,marks]
  | succ d ih =>
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode,marks]
    rw [aux,aux,hits_cons _ _ _ (Nat.mod_lt _ (by decide)),ih,pow_succ]
    ring

theorem mark_lt (d a : ℕ) : marks d a < 16^d := by
  induction d generalizing a with
  | zero => simp [marks]
  | succ d ih =>
    have h := ih (a/10)
    simp only [marks,pow_succ]
    split <;> omega

theorem mark_small (d a : ℕ) (ha:a<10^d) : marks (d+1) a=marks d a := by
  induction d generalizing a with
  | zero =>
    have z : a=0 := by simpa using ha
    subst a;rfl
  | succ d ih =>
    have h : a/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change 16*marks (d+1) (a/10)+_=16*marks d (a/10)+_
    rw [ih _ h]

theorem mark_witness (d a : ℕ) (h : marks d a ≠ 0) :
    ∃ j<d, a/10^j%10=7 := by
  induction d generalizing a with
  | zero => contradiction
  | succ d ih =>
    by_cases z : a%10=7
    · exact ⟨0,by omega,by simpa using z⟩
    · have hh : marks d (a/10)≠0 := by simpa [marks,z] using h
      obtain ⟨j,hj,w⟩ := ih _ hh
      refine ⟨j+1,by omega,?_⟩
      rw [Nat.div_div_eq_div_mul] at w
      simpa [pow_succ,Nat.mul_comm] using w

def forceN {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with | 0 => f 0 | k+1 => f (k+1)
theorem forceN_eq {α : Type} (v : ℕ) (f : ℕ → α) : forceN v f = f v := by cases v <;> rfl

def modular (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1%m
  | f+1,b,e =>
    if e=0 then 1%m else
      forceN ((b*b)%m) fun t => forceN (modular m f t (e/2)) fun z =>
        if e%2=1 then (z*b)%m else z

def enc3 : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,r => forceN (r/1000) fun q =>
    (enc3 k q <<< 12) + (r%10 + 16*((r/10)%10)+256*((r/100)%10))

theorem modular_spec (m f b e : ℕ) (h : e<2^f) : modular m f b e = b^e%m := by
  induction f generalizing b e with
  | zero =>
    have : e=0 := by simpa using h
    subst e;simp [modular]
  | succ f ih =>
    have he : e/2 < 2^f := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    simp only [modular,forceN_eq]
    by_cases z : e=0
    · simp [z]
    rw [if_neg z,ih _ _ he]
    have lift : ((b*b)%m)^(e/2) ≡ (b*b)^(e/2) [MOD m] :=
      (Nat.mod_modEq _ _).pow _
    by_cases parity : e%2=1
    · rw [if_pos parity]
      have ev : 2*(e/2)+1=e := by omega
      have useful : ((((b*b)%m)^(e/2))%m)*b ≡ (b*b)^(e/2)*b [MOD m] :=
        ((Nat.mod_modEq _ _).trans lift).mul_right b
      rw [show (b*b)^(e/2)*b=b^e by rw [←pow_two,←pow_mul,←pow_succ,ev]] at useful
      exact useful
    · rw [if_neg parity]
      have ev : 2*(e/2)=e := by omega
      rw [←pow_two,←pow_mul,ev] at lift
      simpa only [Nat.ModEq,pow_two] using lift

theorem encode_blocks (a j d : ℕ) :
    encode (j+d) a = 16^j*encode d (a/10^j)+encode j a := by
  induction j generalizing a with
  | zero => simp [encode]
  | succ j ih =>
    rw [Nat.succ_add,encode,ih,encode,Nat.div_div_eq_div_mul]
    rw [show 10*10^j=10^(j+1) by ring,pow_succ (16:ℕ)]
    ring

theorem enc3_spec (g r : ℕ) : enc3 g r = encode (3*g) r := by
  induction g generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [enc3,forceN_eq,ih,Nat.mul_succ]
    rw [Nat.add_comm (3*k) 3,encode_blocks,Nat.shiftLeft_eq]
    simp only [encode]
    norm_num [Nat.div_div_eq_div_mul]
    ring

def geom (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b*geom b n+1
theorem geom_id (b n : ℕ) (hb : 1 < b) : (b-1)*geom b n+1=b^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,pow_succ,←ih]
    have h : b-1+1=b := by omega
    nlinarith
theorem geom_closed (b n : ℕ) (hb : 1 < b) : (b^n-1)/(b-1)=geom b n := by
  rw [←geom_id b n hb,Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by omega)
theorem ones_geom (t : ℕ) : ones t=geom 16 t := by induction t with
  | zero => rfl
  | succ n ih => simp [ones,geom,ih]

theorem low_mark_witness {d a : ℕ} (h : ((marks d (a%10^d)+(16^d-1)) &&& 16^d) ≠ 0) :
    ∃ j<d, a/10^j%10=7 := by
  have hn : marks d (a%10^d) ≠ 0 := by
    intro zero
    apply h
    rw [zero,zero_add,Nat.and_comm,show 16^d=2^(4*d) by rw [pow_mul];rfl,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
  obtain ⟨j,hj,w⟩ := mark_witness d (a%10^d) hn
  refine ⟨j,hj,?_⟩
  have ds : 10^d=10^j*10^(d-j) := by rw [←pow_add]; congr 1; omega
  rw [ds,Nat.mod_mul_right_div_self] at w
  rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : d-j≠0))] at w

theorem tag_piece (d u m g A a : ℕ) :
  ((hits (lane d*u+ones (d+1)) (lane d*A+encode d a) + (lane d*m+(16^d-1))) &&& (lane d*g+16^d)) =
   lane d*((hits u A + m) &&& g)+ ((marks d (a%10^d)+(16^d-1)) &&& 16^d) := by
  have bound := Nat.mod_lt a (by positivity : 0<10^d)
  have ha : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
  have sh : lane d=2^(4*(d+1)) := by dsimp [lane];rw [pow_mul];rfl
  rw [ha]
  simp only [lane]
  change (hits (16^(d+1)*u+ones (d+1)) _ + _) &&& _ = _
  rw [hits_chunk,mark_small _ _ bound]
  have e (h k z t : ℕ) : 16^(d+1)*h+k+(16^(d+1)*z+t)=16^(d+1)*(h+z)+(k+t) := by ring
  change (16^(d+1)*_+_+(16^(d+1)*_+_)) &&& _=_
  rw [e]
  change (lane d*_+(marks d (a%10^d)+(16^d-1))) &&& (lane d*g+16^d)=lane d*((hits u A+m) &&& g)+((marks d (a%10^d)+(16^d-1)) &&& 16^d)
  rw [sh,and_split]
  · have h:=mark_lt d (a%10^d)
    rw [←sh,lane,pow_succ];omega
  · rw [←sh,lane,pow_succ]
    have h : 0<16^d := by positivity
    omega

abbrev Lanes := List (ℕ × ℕ)
def vunits : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vunits t+ones (d+1)
def vmask : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vmask t+(16^d-1)
def vguards : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vguards t+16^d
def vpack : Lanes → ℕ
  | [] => 0
  | (d,a)::t => lane d*vpack t+encode d a
def vscale (k : ℕ) (t : Lanes) : Lanes := t.map (fun (d,a) => (d,k*a))

def vg (codes : ℕ) := 20+4*(codes%16)
def vd (codes : ℕ) := 3*vg codes

def vtag (t : Lanes) := (hits (vunits t) (vpack t) + vmask t) &&& vguards t

theorem vtag_sound (t : Lanes) (h : vtag t = vguards t) :
    ∀ p ∈ t, ∃ j<p.1, p.2/10^j%10=7 := by
  induction t with
  | nil => simp
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    change ((hits (lane d*vunits t+ones (d+1)) (lane d*vpack t+encode d a) +
      (lane d*vmask t+(16^d-1))) &&& (lane d*vguards t+16^d))=lane d*vguards t+16^d at h
    rw [tag_piece] at h
    let l := (marks d (a%10^d)+(16^d-1)) &&& 16^d
    change lane d*vtag t+l=lane d*vguards t+16^d at h
    have hl : l≤16^d := Nat.and_le_right
    have hp : 0<16^d := by positivity
    have hp' : 0<lane d := by dsimp [lane];positivity
    have bound : 16^d<lane d := by rw [lane,pow_succ];omega
    have tail : vtag t=vguards t := by
      have z := congrArg (fun x => x/lane d) h
      change (lane d*_+l)/lane d=(_+_)/lane d at z
      rwa [Nat.mul_add_div hp',Nat.div_eq_of_lt (lt_of_le_of_lt hl bound),
        Nat.mul_add_div hp',Nat.div_eq_of_lt bound,Nat.add_zero,Nat.add_zero] at z
    rw [tail] at h
    have low : l=16^d := Nat.add_left_cancel h
    intro p mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact low_mark_witness (by change l≠0;omega)
    · exact ih tail p rest

theorem vshape (t : Lanes) (s : ℕ) :
    vunits (vscale s t)=vunits t ∧ vmask (vscale s t)=vmask t ∧ vguards (vscale s t)=vguards t := by
  induction t with
  | nil => simp [vscale]
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    simp only [vscale,List.map_cons,vunits,vmask,vguards] at *
    simp only [ih.1,ih.2.1,ih.2.2,and_self]

def f9 (u x z : ℕ) := (x ^^^ ((x ^^^ z)>>>4)) &&& u
def raw9 (u x c : ℕ) :=
  let z := 15*x+c
  z-6*f9 u x z
def sweep9 (u mask guard : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,x =>
    (((hits u x + mask) &&& guard) == guard) &&
      forceN (forceN (15*x) fun z => (z-6*f9 u x z) &&& mask) (sweep9 u mask guard n)

def seed9 (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^240) fun q =>
    (seed9 jump n (c/16) q <<< (8*(vd c+1))) +
    (enc3 (vg c) ((3*r)%10^240) <<< (4*(vd c+1))) + enc3 (vg c) r

def word9 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d => forceN (f d) fun v =>
    (word9 f n (c/16) <<< (8*(d+1))) + (v <<< (4*(d+1))) + v

def vtest7 (start W T codes : ℕ) : Bool :=
  forceN (word9 (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (word9 (fun d => 16^d-1) W codes) fun mask =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^240) 32 3 (2*T)) fun jump =>
  forceN (modular (10^240) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => sweep9 u mask guard T x

theorem xor_bound (a b : ℕ) : a ^^^ b ≤ a+b := by
  induction a using Nat.div2Induction generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · simp
    have r := ih ha (b/2)
    have shift : (a ^^^ b)/2 = (a/2) ^^^ (b/2) := by
      change (a ^^^ b)/2^1=_
      rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib]
      simp [Nat.shiftRight_eq_div_pow]
    have lo : (a ^^^ b)%2≤a%2+b%2 := by
      change (a ^^^ b)%2^1≤_
      rw [Nat.xor_mod_two_pow]
      norm_num
      rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
        rcases Nat.mod_two_eq_zero_or_one b with k|k <;> simp [h,k]
    omega

theorem raw9_cons (u a d c : ℕ) (hd : d<10) (hc : c≤8) :
    raw9 (16*u+1) (16*a+d) c=16*raw9 u a ((9*d+c)/10)+(9*d+c)%10 := by
  let q := (9*d+c)/10
  let Z := 15*a+q
  let low := (15*d+c)%16
  have hq : q≤8 := by dsimp [q];omega
  have eqc : (15*d+c)/16=q := by dsimp [q];omega
  have decomp : 15*(16*a+d)+c=16*Z+low := by dsimp [Z,low];omega
  have sh (x t : ℕ) (ht:t<16) : (16*x+t)>>>4=x := by rw [Nat.shiftRight_eq_div_pow];omega
  have fs : f9 (16*u+1) (16*a+d) (16*Z+low) = 16*f9 u a Z+(d-q) := by
    have hi := sh a d (by omega)
    have zs := sh Z low (Nat.mod_lt _ (by decide))
    unfold f9
    rw [Nat.shiftRight_xor_distrib,hi,zs,split_and,Nat.shiftRight_xor_distrib,hi]
    congr 1
    change ((16*a+d) ^^^ (a ^^^ Z)) % 2^1 = _
    rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow]
    change ((16*a+d)%2 ^^^ (a%2 ^^^ (Z%2))) = _
    rw [show (16*a+d)%2=d%2 by omega,show Z%2=(a%2+q%2)%2 by dsimp [Z];omega]
    have close : q=d ∨ q+1=d := by dsimp [q];omega
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
      rcases Nat.mod_two_eq_zero_or_one d with k|k <;>
      rcases Nat.mod_two_eq_zero_or_one q with j|j <;>
      simp only [h,k,j] <;> norm_num <;> omega
  have lower : 6*f9 u a Z≤Z := by
    have f : f9 u a Z≤a ^^^ ((a ^^^ Z)>>>4) := Nat.and_le_left
    have h0 := xor_bound a ((a ^^^ Z)>>>4)
    have h1 := xor_bound a Z
    rw [Nat.shiftRight_eq_div_pow] at f h0
    dsimp [Z] at *
    omega
  have unit : low=6*(d-q)+(9*d+c)%10 := by dsimp [low,q];omega
  simp only [raw9,decomp,fs]
  change 16*Z+low-6*(16*f9 u a Z+(d-q))=16*(Z-6*f9 u a Z)+(9*d+c)%10
  omega

theorem raw9_chunk (d u A a c : ℕ) (ha : a<10^d) (hc : c≤8) :
    raw9 (16^d*u+ones d) (16^d*A+encode d a) c =
      16^d*raw9 u A ((9*a+c)/10^d)+encode d (9*a+c) := by
  induction d generalizing a c with
  | zero =>
    have za : a=0 := by simpa using ha
    simp [za,encode,ones]
  | succ d ih =>
    have ha' : a/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    let k := (9*(a%10)+c)/10
    have hk : k≤8 := by dsimp [k];omega
    have carry : 9*(a/10)+k=(9*a+c)/10 := by dsimp [k];omega
    have unit : (9*(a%10)+c)%10=(9*a+c)%10 := by omega
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode]
    rw [aux,aux,raw9_cons _ _ _ _ (Nat.mod_lt _ (by decide)) hc]
    change 16*raw9 (16^d*u+ones d) (16^d*A+encode d (a/10)) k+_ = _
    rw [ih _ _ ha' hk,carry,unit,Nat.div_div_eq_div_mul]
    rw [show 10*10^d=10^(d+1) by ring,pow_succ (16:ℕ)]
    ring

theorem nine_piece (d u m A a : ℕ) :
  (raw9 (lane d*u+ones (d+1)) (lane d*A+encode d a) 0 &&& (lane d*m+(16^d-1))) =
    lane d*(raw9 u A 0 &&& m)+encode d (9*a) := by
  have bound := Nat.mod_lt a (by positivity : 0<10^d)
  have big : 0<10^d := by positivity
  have ha : a%10^d<10^(d+1) := by rw [pow_succ];omega
  have hsmall : (9*(a%10^d)+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have enc : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
  rw [enc]
  simp only [lane]
  rw [raw9_chunk _ _ _ _ _ ha (by decide),hsmall,Nat.add_zero]
  have sh : 16^(d+1)=2^(4*(d+1)) := by rw [pow_mul];rfl
  rw [sh,and_split]
  · congr 1
    have h : 16^d=2^(4*d) := by rw [pow_mul];rfl
    rw [h,Nat.and_two_pow_sub_one_eq_mod,←h,encode_low,Nat.add_zero,←encode_mod d (9*(a%10^d))]
    have lift : (9*(a%10^d))%10^d=(9*a)%10^d := ((Nat.mod_modEq _ _).mul_left 9)
    rw [lift,encode_mod]
  · rw [←sh];exact encode_lt ..
  · have pos : 0<16^d := by positivity
    rw [←sh,pow_succ];omega

theorem vnine (t : Lanes) :
    (raw9 (vunits t) (vpack t) 0 &&& vmask t)=vpack (vscale 9 t) := by
  induction t with
  | nil => rfl
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    simp only [vunits,vpack,vmask,vscale,List.map_cons] at *
    rw [nine_piece,ih]

theorem vsweep9_sound (t : ℕ) (xs : Lanes)
    (pass : sweep9 (vunits xs) (vmask xs) (vguards xs) t (vpack xs)=true) :
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (9^l*p.2)/10^j%10=7 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep9,forceN_eq,Bool.and_eq_true,beq_iff_eq] at pass
    have step : (15*vpack xs-6*f9 (vunits xs) (vpack xs) (15*vpack xs)) &&& vmask xs = vpack (vscale 9 xs) := by
      simpa only [raw9,Nat.add_zero] using vnine xs
    rw [step] at pass
    intro l hl p hp
    cases l with
    | zero => simpa using vtag_sound xs pass.1 p hp
    | succ l =>
      have eqs := vshape xs 9
      have go : sweep9 (vunits (vscale 9 xs)) (vmask (vscale 9 xs)) (vguards (vscale 9 xs)) t (vpack (vscale 9 xs))=true := by
        rw [eqs.1,eqs.2.1,eqs.2.2];exact pass.2
      have mem : (p.1,9*p.2)∈vscale 9 xs := List.mem_map.mpr ⟨p,hp,rfl⟩
      obtain ⟨j,hj,dig⟩:=ih (vscale 9 xs) go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

def rows9 (T : ℕ) : ℕ → ℕ → ℕ → Lanes
  | 0,_,_ => []
  | n+1,c,a => (vd c,3^a)::(vd c,3^(a+1))::rows9 T n (c/16) (a+2*T)

theorem word9_spec (a T n c : ℕ) :
    word9 (fun d => (16^(d+1)-1)/15) n c = vunits (rows9 T n c a) ∧
    word9 (fun d => 16^d-1) n c = vmask (rows9 T n c a) ∧
    word9 (fun d => 16^d) n c = vguards (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih (a+2*T) (c/16)
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have e : (16^(vd c+1)-1)/15=ones (vd c+1) := by rw [ones_geom];exact geom_closed 16 _ (by decide)
    simp only [word9,forceN_eq,Nat.shiftLeft_eq,rows9,vunits,vmask,vguards,h.1,h.2.1,h.2.2,bits,dbl,e]
    exact ⟨by ring,by ring,by ring⟩

theorem seed9_spec (a T n c : ℕ) :
    seed9 (3^(2*T)%10^240) n c (3^a%10^240)=vpack (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have bound : vd c≤240 := by dsimp [vd,vg];omega
    have dvd : 10^vd c ∣ 10^240 := pow_dvd_pow 10 bound
    have enc (e : ℕ) : enc3 (vg c) (3^e%10^240)=encode (vd c) (3^e) := by
      rw [enc3_spec];change encode (vd c) _=_
      rw [←encode_mod (vd c) (3^e%10^240),Nat.mod_mod_of_dvd _ dvd,encode_mod]
    have succ3 : (3*(3^a%10^240))%10^240=3^(a+1)%10^240 := by
      rw [Nat.mul_mod_mod,pow_succ' 3 a]
    simp only [seed9,forceN_eq,←Nat.mul_mod,←pow_add,ih,rows9,vpack,Nat.shiftLeft_eq,bits,dbl,succ3,enc]
    ring

theorem rows9_mem (a T n c i e : ℕ) (hi : i<n) (he : e<2) :
    ∃ d, (d,3^(a+i*(2*T)+e)) ∈ rows9 T n c a := by
  induction n generalizing a c i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have z : e=0 ∨ e=1 := by omega
      rcases z with rfl|rfl <;> exact ⟨vd c,by simp [rows9]⟩
    | succ i =>
      obtain ⟨d,mem⟩:=ih (a+2*T) (c/16) i (by omega)
      have eqn : a+(i+1)*(2*T)+e=a+2*T+i*(2*T)+e := by ring
      exact ⟨d,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rwa [eqn]))⟩

theorem vtest7_sound (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest7 a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*(2*T)) :
    ∃ j, (3^k)/10^j%10=7 := by
  simp only [vtest7,forceN_eq,modular_spec _ _ _ _ ht,modular_spec _ _ _ _ ha,seed9_spec] at pass
  have sh:=word9_spec a T W c
  rw [sh.1,sh.2.1,sh.2.2] at pass
  have tpos : 0<2*T := by
    by_contra! zero
    have z : T=0 := by omega
    simp [z] at hi
    omega
  let q := (k-a)/(2*T)
  let r := (k-a)%(2*T)
  have bound : q<W := (Nat.div_lt_iff_lt_mul tpos).2 (by omega)
  have rb : r<2*T := Nat.mod_lt _ tpos
  obtain ⟨d,mem⟩ := rows9_mem a T W c q (r%2) bound (Nat.mod_lt _ (by decide))
  obtain ⟨j,_,dig⟩ := vsweep9_sound T _ pass (r/2) (by omega) _ mem
  have eqn : 2*(r/2)+(a+q*(2*T)+r%2)=k := by
    have z:=Nat.mod_add_div (k-a) (2*T)
    rw [Nat.mul_comm (2*T)] at z
    change r+q*(2*T)=k-a at z
    omega
  change 9^(r/2)*3^(a+q*(2*T)+r%2)/10^j%10=7 at dig
  rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_add,eqn] at dig
  exact ⟨j,dig⟩

private lemma nd (j : ℕ) : ∀ x : ℕ, 7 ∉ Nat.digits 10 x → x / 10 ^ j % 10 ≠ 7 := by
  induction j with
  | zero =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
      rw [pow_zero, Nat.div_one]
      exact fun h2 => h.1 h2.symm
  | succ j ih =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
      have := ih (x / 10) h.2
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this

def Covers (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k < hi → 7 ∈ Nat.digits 10 (3^k)

theorem covers_seven (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest7 a W T c=true) : Covers a (a+W*(2*T)) := by
  intro k l h
  obtain ⟨j,v⟩ := vtest7_sound a W T c ha ht pass l h
  by_contra miss
  exact nd j _ miss v

theorem covers_join {a b c : ℕ} (left : Covers a b) (right : Covers b c) : Covers a c := by
  intro k lo hi
  by_cases h : k<b
  · exact left k lo h
  · exact right k (by omega) hi

end SevenDigits

namespace SevenDigits

/- Each hexadecimal nibble selects 60 + 12*d decimal places for one pair of lanes.
The kernel checks the resulting precision at every exponent in the interval. -/

private def precision0 : ℕ := 0x3222234222332233343233532323432333333222342243333352313234423342333323343422324323323434323322525333353223343223223334443224243653422333333444222233222393243323323343344333233434222632332252513243232233222333223422532125453243543221255544232253522322438234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass0 : PLift (vtest7 40000 256 4096 precision0 = true) := ⟨by decide +kernel⟩
private theorem block0 : Covers 40000 2137152 :=
  covers_seven 40000 256 4096 precision0 (by decide) (by decide) pass0.down

private def precision1 : ℕ := 0x332123522321233244433243321232433334224233443223333324434322336233242335233335252544423253432423262434323542233223123333242322253244336222226443233234333245a343443223725243332342333333223365323333513233333134323333522424443333444324324434222433243423323534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass1 : PLift (vtest7 2137152 256 4096 precision1 = true) := ⟨by decide +kernel⟩
private theorem block1 : Covers 2137152 4234304 :=
  covers_seven 2137152 256 4096 precision1 (by decide) (by decide) pass1.down

private def precision2 : ℕ := 0x2114343334344323432423443332333233334432232334334143332233323332233224334533423433422343323243332242223322532433532344334522322524413234334233532333234534325333242335264534234335324135332242322233443434336234434525324223435336133334123444332342241333323333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass2 : PLift (vtest7 4234304 256 4096 precision2 = true) := ⟨by decide +kernel⟩
private theorem block2 : Covers 4234304 6331456 :=
  covers_seven 4234304 256 4096 precision2 (by decide) (by decide) pass2.down

private def precision3 : ℕ := 0x2253323544633356542254243342433545442223452143323234422245243233543343342432223134323223532123223224335246335332422333233223232434634223243322543233233224442223333333244352433212243235543233223633423324232253432422333242242233334382524322224334543333243233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass3 : PLift (vtest7 6331456 256 4096 precision3 = true) := ⟨by decide +kernel⟩
private theorem block3 : Covers 6331456 8428608 :=
  covers_seven 6331456 256 4096 precision3 (by decide) (by decide) pass3.down

private def precision4 : ℕ := 0x3333442245433434334432223343554432335332134354441223325335242542433732223223324433225253333243342332443362323353342343343233242252233222223235423247213335263217423433253423322242523222322423333343243253242544422223453342242313534343745542232343425323332332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass4 : PLift (vtest7 8428608 256 4096 precision4 = true) := ⟨by decide +kernel⟩
private theorem block4 : Covers 8428608 10525760 :=
  covers_seven 8428608 256 4096 precision4 (by decide) (by decide) pass4.down

private def precision5 : ℕ := 0x4332223323522334324432323333333222332324242333322433234234343333342222234223323332233323324224434322254434421243232247443323333242243323465235342322242324362533212222232342437222217536424246465233323223333223442423431234324342452353222323155233433252243432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass5 : PLift (vtest7 10525760 256 4096 precision5 = true) := ⟨by decide +kernel⟩
private theorem block5 : Covers 10525760 12622912 :=
  covers_seven 10525760 256 4096 precision5 (by decide) (by decide) pass5.down

private def precision6 : ℕ := 0x3236363243562322253334333223453323534353563443343323353322342423223423333236353344331322232455223242332333222453324232243224353453233322345335332343332433332454232342223353344322322423532254232233333342422252223244443232433233423232243325342523333335362225
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass6 : PLift (vtest7 12622912 256 4096 precision6 = true) := ⟨by decide +kernel⟩
private theorem block6 : Covers 12622912 14720064 :=
  covers_seven 12622912 256 4096 precision6 (by decide) (by decide) pass6.down

private def precision7 : ℕ := 0x5332232336522233324322222234332323334223433333243234424234512235a32234324333233522533334333352133323134344334452252334352233356346343443424435243424242222132331244342332322343442422441522332433243252226433324232323335335443333424343234322632232323562522543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass7 : PLift (vtest7 14720064 256 4096 precision7 = true) := ⟨by decide +kernel⟩
private theorem block7 : Covers 14720064 16817216 :=
  covers_seven 14720064 256 4096 precision7 (by decide) (by decide) pass7.down

private def precision8 : ℕ := 0x2432434542233133443522315312543272232323523232333225344433331222221623432612325433472433533224633251232334322423332343265333135335223532323234243322323133434223222333322324324553323334323346332233334324423272342241235415322324323322313152433346223335333424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass8 : PLift (vtest7 16817216 256 4096 precision8 = true) := ⟨by decide +kernel⟩
private theorem block8 : Covers 16817216 18914368 :=
  covers_seven 16817216 256 4096 precision8 (by decide) (by decide) pass8.down

private def precision9 : ℕ := 0x2533236532325532345223332221533333333213264322233424233231333413624223422243322342242334223322233322432353263253632352434135323433333222433544342223334233233332422224323333754233243414226344332233422242332222534422322323323324243535332424432233426533322234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass9 : PLift (vtest7 18914368 256 4096 precision9 = true) := ⟨by decide +kernel⟩
private theorem block9 : Covers 18914368 21011520 :=
  covers_seven 18914368 256 4096 precision9 (by decide) (by decide) pass9.down

private def precision10 : ℕ := 0x34434224233224523342422322235333523422333433333252232422323423344234232332232432544353222242243324232723643324332323333322225343444222225234a2332343432425442452423423432443334322322233343342333534233523324423413334352353343433122222343343332263313436325333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass10 : PLift (vtest7 21011520 256 4096 precision10 = true) := ⟨by decide +kernel⟩
private theorem block10 : Covers 21011520 23108672 :=
  covers_seven 21011520 256 4096 precision10 (by decide) (by decide) pass10.down

private def precision11 : ℕ := 0x2322223434242343342412243345135333353332543332223253335326233223334443222432323556343225344233333323333234443334243524223432333333234342622332333423322232234353323323223234234343224232333322344144333324332323232223234322824333383324423343244365252332233824
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass11 : PLift (vtest7 23108672 256 4096 precision11 = true) := ⟨by decide +kernel⟩
private theorem block11 : Covers 23108672 25205824 :=
  covers_seven 23108672 256 4096 precision11 (by decide) (by decide) pass11.down

private def precision12 : ℕ := 0x3222426224222345352224343335344535324334232344523243332322373345433433322432323433232222334332533333333223343356623144233422433225222442332234332333424332432343343245343234333434333353323252332523332213232332524422223532335323232231323232332254323323453222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass12 : PLift (vtest7 25205824 256 4096 precision12 = true) := ⟨by decide +kernel⟩
private theorem block12 : Covers 25205824 27302976 :=
  covers_seven 25205824 256 4096 precision12 (by decide) (by decide) pass12.down

private def precision13 : ℕ := 0x2552342334334243333233233321283352221413623324544223323532437343235233363223254422332425342137533222242432424433323432233345232422232322323632452223245224343324326243234325423232253234224362542323533324333332232222333353322224122633634264332463236244443424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass13 : PLift (vtest7 27302976 256 4096 precision13 = true) := ⟨by decide +kernel⟩
private theorem block13 : Covers 27302976 29400128 :=
  covers_seven 27302976 256 4096 precision13 (by decide) (by decide) pass13.down

private def precision14 : ℕ := 0x3453133523243355333424323332221263314233432323433254433434222423234242253324242332231322342442323326334424454433222322233454243243534532432424343423325223834723333324322223324433323233222333453224433434434344323343243432343455343422334253333364323634432335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass14 : PLift (vtest7 29400128 256 4096 precision14 = true) := ⟨by decide +kernel⟩
private theorem block14 : Covers 29400128 31497280 :=
  covers_seven 29400128 256 4096 precision14 (by decide) (by decide) pass14.down

private def precision15 : ℕ := 0x4332344332431423333423533324245333245222322422643433232223332323343233525333123433342343233233361332423142354224342323542333223232223321252442233322343225353223423355331233233323334422321213234243354441233222421411432424222534422336242333133522433444223543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass15 : PLift (vtest7 31497280 256 4096 precision15 = true) := ⟨by decide +kernel⟩
private theorem block15 : Covers 31497280 33594432 :=
  covers_seven 31497280 256 4096 precision15 (by decide) (by decide) pass15.down

private def precision16 : ℕ := 0x2523436444425232333333223232233324334324433224243312323332322245221252344234343424222332333223323233233133424233342425332332323332224433237434332245423415622343623443222334533244333234454223333233323234322233233323313333428232344123343222322223333332352432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass16 : PLift (vtest7 33594432 256 4096 precision16 = true) := ⟨by decide +kernel⟩
private theorem block16 : Covers 33594432 35691584 :=
  covers_seven 33594432 256 4096 precision16 (by decide) (by decide) pass16.down

private def precision17 : ℕ := 0x4414323244233433444212322234233435344332323332223334226224333342442343433423233235554532424423233332322323343233233223222233333533443332232232533323422232243533224243552322342372344453435522224343425224332233335222342223333242524332354333422332333442333243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass17 : PLift (vtest7 35691584 256 4096 precision17 = true) := ⟨by decide +kernel⟩
private theorem block17 : Covers 35691584 37788736 :=
  covers_seven 35691584 256 4096 precision17 (by decide) (by decide) pass17.down

private def precision18 : ℕ := 0x4232232245443342324333335332324326333223332753526334322423232232333244323344135422322252323323654433323424222433332233343344642323342244224234323254223322633238332332442352344423445534243732333325334543444422321433423444523342252323444422223255213332422233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass18 : PLift (vtest7 37788736 256 4096 precision18 = true) := ⟨by decide +kernel⟩
private theorem block18 : Covers 37788736 39885888 :=
  covers_seven 37788736 256 4096 precision18 (by decide) (by decide) pass18.down

private def precision19 : ℕ := 0x2313233562322224343432323545345352333262223533323333222343332443632432633233422212136525233244335254226342363324242236544444223434533244343233252233233322332533217323224333122343335424323335322232243423423323554234444312223333513222313423223342533234523233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass19 : PLift (vtest7 39885888 256 4096 precision19 = true) := ⟨by decide +kernel⟩
private theorem block19 : Covers 39885888 41983040 :=
  covers_seven 39885888 256 4096 precision19 (by decide) (by decide) pass19.down

private def precision20 : ℕ := 0x2247424233233324425254224742334332522135222334542243312432252333233333442353242233523273252443534532343353233234423323242533433251324334334553234352522343332222534332422223434233332524332336433432534443332532243233453533326253222343332423142443333234323322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass20 : PLift (vtest7 41983040 256 4096 precision20 = true) := ⟨by decide +kernel⟩
private theorem block20 : Covers 41983040 44080192 :=
  covers_seven 41983040 256 4096 precision20 (by decide) (by decide) pass20.down

private def precision21 : ℕ := 0x7445232343343224354344232434253223325243423121224333142224436323344332342222333233523523243233353333324323353233322222244232333225424243323423462423313224353232423323343522244323423444344322343433334523642232432433534332343324232232222253344232332333623222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass21 : PLift (vtest7 44080192 256 4096 precision21 = true) := ⟨by decide +kernel⟩
private theorem block21 : Covers 44080192 46177344 :=
  covers_seven 44080192 256 4096 precision21 (by decide) (by decide) pass21.down

private def precision22 : ℕ := 0x3323343324224353253323334232233324224332333268333333333242343325334232332332333424433323454332243433233333343233243434135333422432253623453424434423222422322123343332323263323325233332233322332234462353224453233222353332424333233222344232333432442343333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass22 : PLift (vtest7 46177344 256 4096 precision22 = true) := ⟨by decide +kernel⟩
private theorem block22 : Covers 46177344 48274496 :=
  covers_seven 46177344 256 4096 precision22 (by decide) (by decide) pass22.down

private def precision23 : ℕ := 0x33426512224433333422426443222453252223332222433335233443434323333523232233123123442432343335343547232332433432233325732436233332123342283223252234222c3224222333233233334534332332433324233142224234314233344533635344343323233222342222336342323423324463535223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass23 : PLift (vtest7 48274496 256 4096 precision23 = true) := ⟨by decide +kernel⟩
private theorem block23 : Covers 48274496 50371648 :=
  covers_seven 48274496 256 4096 precision23 (by decide) (by decide) pass23.down

private def precision24 : ℕ := 0x2534462342321435323234323642333433544722344232413222444333212213433224354133244342335433434332444324534334423632343442232335242243322343522624224532235433323224423223532233333444623315453332423233332333233345324352325242333332223341333434323342336423342424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass24 : PLift (vtest7 50371648 256 4096 precision24 = true) := ⟨by decide +kernel⟩
private theorem block24 : Covers 50371648 52468800 :=
  covers_seven 50371648 256 4096 precision24 (by decide) (by decide) pass24.down

private def precision25 : ℕ := 0x3323343334363433235422423225334233522433343234323323323244223333365332422442232524645622443222325433222413233423124233532342433225432322566432432443334232223233332442521333323253223425555342422433333343332233434822334323125335343423344333323242233422243352
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass25 : PLift (vtest7 52468800 256 4096 precision25 = true) := ⟨by decide +kernel⟩
private theorem block25 : Covers 52468800 54565952 :=
  covers_seven 52468800 256 4096 precision25 (by decide) (by decide) pass25.down

private def precision26 : ℕ := 0x4343222232333254333324534333334442273422232332334333343232233424223342433222245342334357443332143224445321352423233333242333653323532333223443421333531337334237223524424332342233322533422313324454553222222522353424234234133424323321431342322323573344323433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass26 : PLift (vtest7 54565952 256 4096 precision26 = true) := ⟨by decide +kernel⟩
private theorem block26 : Covers 54565952 56663104 :=
  covers_seven 54565952 256 4096 precision26 (by decide) (by decide) pass26.down

private def precision27 : ℕ := 0x3223423232324325332422224222434246274734333235332542232433332232344233423342452255342323224445333423222342333133323732323333234234433233324253243332233346333424342334353222233223332432423344234523234232233233263233322333432223333323234335422232231442372344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass27 : PLift (vtest7 56663104 256 4096 precision27 = true) := ⟨by decide +kernel⟩
private theorem block27 : Covers 56663104 58760256 :=
  covers_seven 56663104 256 4096 precision27 (by decide) (by decide) pass27.down

private def precision28 : ℕ := 0x4222323333523433333232226433322243222434234432524234223333524242342324232333433343323223423233323633363324235232123833323354332212342333313324223445332233342352434434232243624234332253223333345234332333324242324452353456325223321323232333453223223443342332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass28 : PLift (vtest7 58760256 256 4096 precision28 = true) := ⟨by decide +kernel⟩
private theorem block28 : Covers 58760256 60857408 :=
  covers_seven 58760256 256 4096 precision28 (by decide) (by decide) pass28.down

private def precision29 : ℕ := 0x4244625422342222234333333323442432422333324373222232443332343353423332423332245335332253442233533323224333322212333443432335223524232232434332332243535322322332233232323321224622223232363252334335353435242652232222232433224534334323333242332332234333433232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass29 : PLift (vtest7 60857408 256 4096 precision29 = true) := ⟨by decide +kernel⟩
private theorem block29 : Covers 60857408 62954560 :=
  covers_seven 60857408 256 4096 precision29 (by decide) (by decide) pass29.down

private def precision30 : ℕ := 0x4234232363342323433225232334142244232323434222332623232423322231263254344233333233432644333332126244643332324323222212322324432542422332363224433521333322242322353254223314334323323343334633443333142232343353422333332324244145324344345334522342336634433433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass30 : PLift (vtest7 62954560 256 4096 precision30 = true) := ⟨by decide +kernel⟩
private theorem block30 : Covers 62954560 65051712 :=
  covers_seven 62954560 256 4096 precision30 (by decide) (by decide) pass30.down

private def precision31 : ℕ := 0x3229352432423243523122433233332253312244234225332325323132242363224523434232333233332453342433244212342432232435324423334234233353333253444244233324435335234422258434233523232322324323333333332433233424224473323323455333342333553224422323324332233442543244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass31 : PLift (vtest7 65051712 256 4096 precision31 = true) := ⟨by decide +kernel⟩
private theorem block31 : Covers 65051712 67148864 :=
  covers_seven 65051712 256 4096 precision31 (by decide) (by decide) pass31.down

private def precision32 : ℕ := 0x2334234333342436343232332225322432223332425222333432322336333333342242325233332342223334352233312343552322543432343423332444232233342352424233342433223324222222442223424522423543333262232343353242532242342423333433233636343443233323347432342222423234424353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass32 : PLift (vtest7 67148864 256 4096 precision32 = true) := ⟨by decide +kernel⟩
private theorem block32 : Covers 67148864 69246016 :=
  covers_seven 67148864 256 4096 precision32 (by decide) (by decide) pass32.down

private def precision33 : ℕ := 0x2514223324335234314332323353233233223332332232324315423225333322523422343223122333225235234323333552333234322243442255242223324343423312343233432414353243332323324222233233435423223433622325454254333445246432434425244343322232332223433333233322434352344222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass33 : PLift (vtest7 69246016 256 4096 precision33 = true) := ⟨by decide +kernel⟩
private theorem block33 : Covers 69246016 71343168 :=
  covers_seven 69246016 256 4096 precision33 (by decide) (by decide) pass33.down

private def precision34 : ℕ := 0x2332423234336323336243342345433524333322233334341336222322312122342444334345243632235435424445344643222242327334322324533222443523232443434243232322333553222432343223232222534332242314423233343122522442473334344223233324346532424343335333322333332322222233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass34 : PLift (vtest7 71343168 256 4096 precision34 = true) := ⟨by decide +kernel⟩
private theorem block34 : Covers 71343168 73440320 :=
  covers_seven 71343168 256 4096 precision34 (by decide) (by decide) pass34.down

private def precision35 : ℕ := 0x2236222433223325332423324343242532232323523233422423422422443433323333223224323333225423212233342213233224232322242232245342322524335443232236144232432435322242324633333324324233326462233332232226324342342323332632335423224343332443253322343342243434225322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass35 : PLift (vtest7 73440320 256 4096 precision35 = true) := ⟨by decide +kernel⟩
private theorem block35 : Covers 73440320 75537472 :=
  covers_seven 73440320 256 4096 precision35 (by decide) (by decide) pass35.down

private def precision36 : ℕ := 0x2244543232243232533734534335332223322253563422443523542343333333443233232332355233222234332322323223344424245433332353222233244332363233223323236433332342553353343222333344222423324332422422333223252244434442422243353335333323351333744423333232423323322323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass36 : PLift (vtest7 75537472 256 4096 precision36 = true) := ⟨by decide +kernel⟩
private theorem block36 : Covers 75537472 77634624 :=
  covers_seven 75537472 256 4096 precision36 (by decide) (by decide) pass36.down

private def precision37 : ℕ := 0x4323332343233342251223332332313163432245342432512435336233331223323344433133334322262453432222242233322232434355532223343332322332354332332322322244432442622323244453224522243323333455325323423334342422343324323454332335473344333243513325633353332232464235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass37 : PLift (vtest7 77634624 256 4096 precision37 = true) := ⟨by decide +kernel⟩
private theorem block37 : Covers 77634624 79731776 :=
  covers_seven 77634624 256 4096 precision37 (by decide) (by decide) pass37.down

private def precision38 : ℕ := 0x6345442237232235343234233334333332324453332525342546322442332524222533324423333433222142343333324524332422332433333534421343344333343333234334234222332233333333332252223242244333333333243353244234532442232423223224324343243622432643345223244332343433333233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass38 : PLift (vtest7 79731776 256 4096 precision38 = true) := ⟨by decide +kernel⟩
private theorem block38 : Covers 79731776 81828928 :=
  covers_seven 79731776 256 4096 precision38 (by decide) (by decide) pass38.down

private def precision39 : ℕ := 0x7433432322342423422234322232372334133454422364332222323324453245233342443232326334323343324632423332334334333463334253332235524424223244413243335343244221222432233344534443354322342322233334342333343133334231244233455323334433334223143322434243522324324223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass39 : PLift (vtest7 81828928 256 4096 precision39 = true) := ⟨by decide +kernel⟩
private theorem block39 : Covers 81828928 83926080 :=
  covers_seven 81828928 256 4096 precision39 (by decide) (by decide) pass39.down

private def precision40 : ℕ := 0x3332232333423232322243332322221235632432343332523324522533235233222224325222324323442232345322142242523322344746423232435443333264334222412323232643524243331222264333521332233226432243222743232226433425333333324241452332233452323242235433232323754323242334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass40 : PLift (vtest7 83926080 256 4096 precision40 = true) := ⟨by decide +kernel⟩
private theorem block40 : Covers 83926080 86023232 :=
  covers_seven 83926080 256 4096 precision40 (by decide) (by decide) pass40.down

private def precision41 : ℕ := 0x2333422333323343342462523223352322234343433425233213223425232263423344342343233333532343362432333333434352334334223346343435323334535434223423422234142225225233662332245225324222342434422233223423422243423334323243433332442243243223225233353342222623342424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass41 : PLift (vtest7 86023232 256 4096 precision41 = true) := ⟨by decide +kernel⟩
private theorem block41 : Covers 86023232 88120384 :=
  covers_seven 86023232 256 4096 precision41 (by decide) (by decide) pass41.down

private def precision42 : ℕ := 0x3463312443133212533343333244244324223242234423334243324322332333433333242233322231622425244345533344322223142233322132223434323222453434232323233334362443533333254332242334342334252532332312234255333235323433433422251222343245312333352333324343423333432224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass42 : PLift (vtest7 88120384 256 4096 precision42 = true) := ⟨by decide +kernel⟩
private theorem block42 : Covers 88120384 90217536 :=
  covers_seven 88120384 256 4096 precision42 (by decide) (by decide) pass42.down

private def precision43 : ℕ := 0x3343524233233242384323332537434232323233422434323343122322332423463332333233235233222622333444352223222543562512423223452224573424224443442233323242243343242244453335332362445234533532351441232343433333433245333262332123523323343223324242434323234332232334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass43 : PLift (vtest7 90217536 256 4096 precision43 = true) := ⟨by decide +kernel⟩
private theorem block43 : Covers 90217536 92314688 :=
  covers_seven 90217536 256 4096 precision43 (by decide) (by decide) pass43.down

private def precision44 : ℕ := 0x4323422322444244324232222343342243324443323462124441322343422233343347233433353622353352334222332333243334233544242344332232533322332333241242252333422532232232341333234334233323323342463332225225633433223368333332333244235633552333433122512442234323332323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass44 : PLift (vtest7 92314688 256 4096 precision44 = true) := ⟨by decide +kernel⟩
private theorem block44 : Covers 92314688 94411840 :=
  covers_seven 92314688 256 4096 precision44 (by decide) (by decide) pass44.down

private def precision45 : ℕ := 0x3222534232233442423323233513262533433423333322323325144432243333222334333323342444434223333253432322334433422426422333423423433247333223314333332223344443515335233244222242336263443424254433242333645243634223332232254424332336432324323424322233342253233324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass45 : PLift (vtest7 94411840 256 4096 precision45 = true) := ⟨by decide +kernel⟩
private theorem block45 : Covers 94411840 96508992 :=
  covers_seven 94411840 256 4096 precision45 (by decide) (by decide) pass45.down

private def precision46 : ℕ := 0x3332341333233223243222433233223223344342224341432332332234123223334762222234233323362233213223324432325233353223542333353243443424352522322344323265423322434323423424513242225323353235144353233424323232323236212222333434333352433333223323232324323323243323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass46 : PLift (vtest7 96508992 256 4096 precision46 = true) := ⟨by decide +kernel⟩
private theorem block46 : Covers 96508992 98606144 :=
  covers_seven 96508992 256 4096 precision46 (by decide) (by decide) pass46.down

private def precision47 : ℕ := 0x4533313434323533324232322223332334434332332333242334332447223333323225322433234323223333332323223336236442273242332434352534223364443352233322323333342332243436432323332232444353223324563222222335244226333323443214342342223243225124332234423343333245342433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass47 : PLift (vtest7 98606144 256 4096 precision47 = true) := ⟨by decide +kernel⟩
private theorem block47 : Covers 98606144 100703296 :=
  covers_seven 98606144 256 4096 precision47 (by decide) (by decide) pass47.down

private def precision48 : ℕ := 0x4322322212243233342522321323333323524232345334322233344235334433323323433322433523343253433344342224522323233242233364564254123233432224333432442344543322432322434262234333523232353443533243454334223132442422324422313243323424242424243222434342362633236223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass48 : PLift (vtest7 100703296 256 4096 precision48 = true) := ⟨by decide +kernel⟩
private theorem block48 : Covers 100703296 102800448 :=
  covers_seven 100703296 256 4096 precision48 (by decide) (by decide) pass48.down

private def precision49 : ℕ := 0x5332333322322122243333245323623232382534232325336425442223532333335433532242544333253332333343224243232432323442542322222252246223423353335322422333423233225332224232236232542223423327234433333533243322233232233332322333231232325323342355323643333233333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass49 : PLift (vtest7 102800448 256 4096 precision49 = true) := ⟨by decide +kernel⟩
private theorem block49 : Covers 102800448 104897600 :=
  covers_seven 102800448 256 4096 precision49 (by decide) (by decide) pass49.down

private def precision50 : ℕ := 0x3232633422323222333252224224324332383242333332434223633422334242334222343333223343424342222232c42423234523323322443333234243433323424433425242224144522323325223235333222633435243245334422244332343523338222353233425652233253323223354233434253333343542443242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass50 : PLift (vtest7 104897600 256 4096 precision50 = true) := ⟨by decide +kernel⟩
private theorem block50 : Covers 104897600 106994752 :=
  covers_seven 104897600 256 4096 precision50 (by decide) (by decide) pass50.down

private def precision51 : ℕ := 0x2343234333333253242232233234332235225323433334446353332235423523242232232323242253422334323452323432243434423334436342333324443333351334324333253332333234433222232333234432225342343433223235343424337323472233223344233432323423344222324233334254222223242433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass51 : PLift (vtest7 106994752 256 4096 precision51 = true) := ⟨by decide +kernel⟩
private theorem block51 : Covers 106994752 109091904 :=
  covers_seven 106994752 256 4096 precision51 (by decide) (by decide) pass51.down

private def precision52 : ℕ := 0x3342225134334232223333224234336413443255323434343332434331223353222222243233335323433326142432332334243223233535332234223343431343233323344343331435523324333325232422343223322524333432334313224344643333234325353242442233422443232222323424223323434463363333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass52 : PLift (vtest7 109091904 256 4096 precision52 = true) := ⟨by decide +kernel⟩
private theorem block52 : Covers 109091904 111189056 :=
  covers_seven 109091904 256 4096 precision52 (by decide) (by decide) pass52.down

private def precision53 : ℕ := 0x2543212453223333323264222222222333222233443332232223423232332434222232443343253351632324332233323253334432323234342323232233432334333423343343525543343413433223224332433254333331653342252442562432433442435415323364344323225333332523343532322222343333322224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass53 : PLift (vtest7 111189056 256 4096 precision53 = true) := ⟨by decide +kernel⟩
private theorem block53 : Covers 111189056 113286208 :=
  covers_seven 111189056 256 4096 precision53 (by decide) (by decide) pass53.down

private def precision54 : ℕ := 0x2243333462532434233442263222334334423423333322322463266153777243333342435332434322355524324323353334232342223323142332333433465343223233353453333122342322333334343244454223334243354343222234344313246354433233723332433213442233242222322323322233326232363325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass54 : PLift (vtest7 113286208 256 4096 precision54 = true) := ⟨by decide +kernel⟩
private theorem block54 : Covers 113286208 115383360 :=
  covers_seven 113286208 256 4096 precision54 (by decide) (by decide) pass54.down

private def precision55 : ℕ := 0x2323333534632253642223332223222523253342223343343222443234327233534443343324334423323222242242352234242214222532535343243234255334265326632232234223233243233433354232323323322422325224444262222633224363343324333325442422332243233256233333333233424323232233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass55 : PLift (vtest7 115383360 256 4096 precision55 = true) := ⟨by decide +kernel⟩
private theorem block55 : Covers 115383360 117480512 :=
  covers_seven 115383360 256 4096 precision55 (by decide) (by decide) pass55.down

private def precision56 : ℕ := 0x4222342333342226323322223224343343334335433232382222343222433343223232463332322232232353334422433322432323447333322223342253324525333226332332343332222232242323333225234464232522244432334224223342423733632334432225422244422433244343633722334633333422233234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass56 : PLift (vtest7 117480512 256 4096 precision56 = true) := ⟨by decide +kernel⟩
private theorem block56 : Covers 117480512 119577664 :=
  covers_seven 117480512 256 4096 precision56 (by decide) (by decide) pass56.down

private def precision57 : ℕ := 0x5323342313453333424222524424324233444441424422323324213324534243444523332234423223232333336222434343532422422322523332232434224232332324434335233232434443322134222633342344332233333243343283244233354224142135323426334236434232344234243243433335434223635432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass57 : PLift (vtest7 119577664 256 4096 precision57 = true) := ⟨by decide +kernel⟩
private theorem block57 : Covers 119577664 121674816 :=
  covers_seven 119577664 256 4096 precision57 (by decide) (by decide) pass57.down

private def precision58 : ℕ := 0x3323535224352334424423254323333524324332332333533333233232232222352432553223446265263532223232233234334332644242133332553342253227336243223422333423236332543445222353232222232422424523314232432433463424323233341223242334523435323343343523424433323223322433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass58 : PLift (vtest7 121674816 256 4096 precision58 = true) := ⟨by decide +kernel⟩
private theorem block58 : Covers 121674816 123771968 :=
  covers_seven 121674816 256 4096 precision58 (by decide) (by decide) pass58.down

private def precision59 : ℕ := 0x4532444333422234334224233534242345433325333254253242332433232333324434434223354323323333244323332523235324323342323372222223226323443433542323265232243353443433332342346234334132333224423143226443234332323453612332342332331232334233532343333432346222353362
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass59 : PLift (vtest7 123771968 256 4096 precision59 = true) := ⟨by decide +kernel⟩
private theorem block59 : Covers 123771968 125869120 :=
  covers_seven 123771968 256 4096 precision59 (by decide) (by decide) pass59.down

private def precision60 : ℕ := 0x2222333442343422233534642423473224323424232322224323422354344342433233332423233343222423334142543442443343223322434242424543224335333223332443322332222224434224233333345322263453523432222713523232224332212422315122333333233332432232332223432336432535332233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass60 : PLift (vtest7 125869120 256 4096 precision60 = true) := ⟨by decide +kernel⟩
private theorem block60 : Covers 125869120 127966272 :=
  covers_seven 125869120 256 4096 precision60 (by decide) (by decide) pass60.down

private def precision61 : ℕ := 0x4314233343332223343431324623423333335223343333234245324442233322343222224222242262342333223334322223314353543348312444232263242424323452522642415432222334454332342324394434233233242223341523332522232353243352523333235443223232333415633432343523424563333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass61 : PLift (vtest7 127966272 256 4096 precision61 = true) := ⟨by decide +kernel⟩
private theorem block61 : Covers 127966272 130063424 :=
  covers_seven 127966272 256 4096 precision61 (by decide) (by decide) pass61.down

private def precision62 : ℕ := 0x2335372253434353225242456336222354233424333323333135532222423346233232334314335242342332223322433242332233333453552443332353333323132223325322344253223323333343223322433344224325432324343442332244832333352143223633232233333335324325333533222434342423243343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass62 : PLift (vtest7 130063424 256 4096 precision62 = true) := ⟨by decide +kernel⟩
private theorem block62 : Covers 130063424 132160576 :=
  covers_seven 130063424 256 4096 precision62 (by decide) (by decide) pass62.down

private def precision63 : ℕ := 0x2273442223333322334342233222324224352434353432353342223342264334423324222433222223346232223232224244323243354334432212232543333322223333332324524234235244263232324435233234244134232544233342332243224233534252224243422132233442414334233332233423443323232253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass63 : PLift (vtest7 132160576 256 4096 precision63 = true) := ⟨by decide +kernel⟩
private theorem block63 : Covers 132160576 134257728 :=
  covers_seven 132160576 256 4096 precision63 (by decide) (by decide) pass63.down

private def precision64 : ℕ := 0x2243333332232222274332322543443333222332233422563322333522324832533333322323322222423236222235352333342243323237334423362333322232333243254342225433356243243223434232423223432524323222335542443543233333333453323522343523454224423262423342343442334232235544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass64 : PLift (vtest7 134257728 256 4096 precision64 = true) := ⟨by decide +kernel⟩
private theorem block64 : Covers 134257728 136354880 :=
  covers_seven 134257728 256 4096 precision64 (by decide) (by decide) pass64.down

private def precision65 : ℕ := 0x2324233443433332323362253233232343232336226343324153322323544433622244233344634222352234543432252133423332333334235334433453232322144222353324234432422253424244322256343432242352233344333343224234333222442332323323222443322234343434333433353333725226324432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass65 : PLift (vtest7 136354880 256 4096 precision65 = true) := ⟨by decide +kernel⟩
private theorem block65 : Covers 136354880 138452032 :=
  covers_seven 136354880 256 4096 precision65 (by decide) (by decide) pass65.down

private def precision66 : ℕ := 0x3144344423242332436233323242323324442172443133234342243325244442433333254222332223333443445324236243322323242523225333432542243323233233332433262323234333443332225225442422244226574323533343352326323333232324243423232534353222243244232433233352314423332644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass66 : PLift (vtest7 138452032 256 4096 precision66 = true) := ⟨by decide +kernel⟩
private theorem block66 : Covers 138452032 140549184 :=
  covers_seven 138452032 256 4096 precision66 (by decide) (by decide) pass66.down

private def precision67 : ℕ := 0x4233433222432352443334443242232223333234223228323231442432443343325242333354253322333543435332533353342424722425423533732344542223316333432322332334534423233245323352334234233535232223432153623433342443414233323342333222422243235354232334224622252735412223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass67 : PLift (vtest7 140549184 256 4096 precision67 = true) := ⟨by decide +kernel⟩
private theorem block67 : Covers 140549184 142646336 :=
  covers_seven 140549184 256 4096 precision67 (by decide) (by decide) pass67.down

private def precision68 : ℕ := 0x2323255235244323452523233223324324223323332243253532243422123345323233512243343335242513233333343323324563233332235512332421254263232322233332524243234322254443435363321343234332344424424334326622323253352435325622422232423343422324342234343233322532443243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass68 : PLift (vtest7 142646336 256 4096 precision68 = true) := ⟨by decide +kernel⟩
private theorem block68 : Covers 142646336 144743488 :=
  covers_seven 142646336 256 4096 precision68 (by decide) (by decide) pass68.down

private def precision69 : ℕ := 0x2333322423323424432333335235342222223322245422235331432352336233323223222323523543453333845634554312332252232334332243423221223323332232233333331522323422732434332332332234343335232531263334332543322324235233343333214232423332335322335234223423322333443342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass69 : PLift (vtest7 144743488 256 4096 precision69 = true) := ⟨by decide +kernel⟩
private theorem block69 : Covers 144743488 146840640 :=
  covers_seven 144743488 256 4096 precision69 (by decide) (by decide) pass69.down

private def precision70 : ℕ := 0x3432443442322442333334262234234332364223323323324234332222422333323323342432324422424424324442323323542433323353431342223332233234223444414632524314342225336335262322425332432343442253233433222335342434244342342333235483264323343332223333232323234223523243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass70 : PLift (vtest7 146840640 256 4096 precision70 = true) := ⟨by decide +kernel⟩
private theorem block70 : Covers 146840640 148937792 :=
  covers_seven 146840640 256 4096 precision70 (by decide) (by decide) pass70.down

private def precision71 : ℕ := 0x3234322323333332432344332314233124533234233247344343342324326633143333223423324231433442322234233432634272223223343342233234444226234215553333333223343a22232422542335422343234334234133543444534333322326255344435332423333236423223335222343334532462351422533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass71 : PLift (vtest7 148937792 256 4096 precision71 = true) := ⟨by decide +kernel⟩
private theorem block71 : Covers 148937792 151034944 :=
  covers_seven 148937792 256 4096 precision71 (by decide) (by decide) pass71.down

private def precision72 : ℕ := 0x2122234442223442332344523435134321422233444436312142333243123132334322343432243332523232433333442442342533433323324432233242233422232233322292342343423342232126322742243422333352321434323322533222322223322342342333245423233413213532333432342322224244523363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass72 : PLift (vtest7 151034944 256 4096 precision72 = true) := ⟨by decide +kernel⟩
private theorem block72 : Covers 151034944 153132096 :=
  covers_seven 151034944 256 4096 precision72 (by decide) (by decide) pass72.down

private def precision73 : ℕ := 0x2424323223434334233243354233234333443224334322232553524332242235542433233223324332323253334343241343232422323322233423324243533333153362334234392222222525423343324415312533243224332252334423342324534232333332223253343232232332232233234323233332323234445322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass73 : PLift (vtest7 153132096 256 4096 precision73 = true) := ⟨by decide +kernel⟩
private theorem block73 : Covers 153132096 155229248 :=
  covers_seven 153132096 256 4096 precision73 (by decide) (by decide) pass73.down

private def precision74 : ℕ := 0x3223322332143433332342433423353332333342222232523323242332233353234222222434333155244233233233233312333222423334333334233333334143222224644533433223322422233433334352333533333227243333334333632333335243333353334352235333333332457343444423332333543454332622
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass74 : PLift (vtest7 155229248 256 4096 precision74 = true) := ⟨by decide +kernel⟩
private theorem block74 : Covers 155229248 157326400 :=
  covers_seven 155229248 256 4096 precision74 (by decide) (by decide) pass74.down

private def precision75 : ℕ := 0x4332234322432364233232342324553222233243232133433232452233633322226222234324662333454424632223243424223623343432223332536323223244232442323235443425322224434325533322432436443223343333334332342233223235334332332432333325332434543344435233233222242333223234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass75 : PLift (vtest7 157326400 256 4096 precision75 = true) := ⟨by decide +kernel⟩
private theorem block75 : Covers 157326400 159423552 :=
  covers_seven 157326400 256 4096 precision75 (by decide) (by decide) pass75.down

private def precision76 : ℕ := 0x2332224562233423245322445543233332334234233322236246222332443343543243325422333242234433152123432225223343234232224333332333433242333233334242332223232135343343433422234333423222352224132435223542432323352422343233422335623223452423432422333334333332334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass76 : PLift (vtest7 159423552 256 4096 precision76 = true) := ⟨by decide +kernel⟩
private theorem block76 : Covers 159423552 161520704 :=
  covers_seven 159423552 256 4096 precision76 (by decide) (by decide) pass76.down

private def precision77 : ℕ := 0x2844354243243234433345323234123543222423243332433232252332343334433222323454345254224542432534332243224425323433242333332332522423344234343325233342245536334222432234433333253233341332232322423343323542322244544324323243342333443352233342434423343223343233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass77 : PLift (vtest7 161520704 256 4096 precision77 = true) := ⟨by decide +kernel⟩
private theorem block77 : Covers 161520704 163617856 :=
  covers_seven 161520704 256 4096 precision77 (by decide) (by decide) pass77.down

private def precision78 : ℕ := 0x3333444223335332442432722433233442333332372224322223416324542344435433433333243141232335333223462153332223223334342422414232223223323312423452334333233244322343442222424232253333433413323333335233433233523333233333224522333423222323262233235442432423433542
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass78 : PLift (vtest7 163617856 256 4096 precision78 = true) := ⟨by decide +kernel⟩
private theorem block78 : Covers 163617856 165715008 :=
  covers_seven 163617856 256 4096 precision78 (by decide) (by decide) pass78.down

private def precision79 : ℕ := 0x2235326342213323242133223243464253333222243433234433333324342312333323222254433323124534332433244534222525223325244432233433123123233323223243444223332436324453223343232434152452233232324445323232343444262433233522335333313333375222723353223333322232244434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass79 : PLift (vtest7 165715008 256 4096 precision79 = true) := ⟨by decide +kernel⟩
private theorem block79 : Covers 165715008 167812160 :=
  covers_seven 165715008 256 4096 precision79 (by decide) (by decide) pass79.down

private def precision80 : ℕ := 0x6535473222333433323344354253332332353332323433325254434234254234335434525242323344323324342343232336234332222243234532332233242233435332232222452122342233333233422134346523423442343242522235332333532341632233241334332333522453322333632323334434245224432445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass80 : PLift (vtest7 167812160 256 4096 precision80 = true) := ⟨by decide +kernel⟩
private theorem block80 : Covers 167812160 169909312 :=
  covers_seven 167812160 256 4096 precision80 (by decide) (by decide) pass80.down

private def precision81 : ℕ := 0x2233423232423425433333323233425332243424222425334242434334222324422332223433332432342254445443543433222343433422433342322244323343333245243222324343453443366334343313533222434443242334224332221223242242342322332235224333233233224433332322234234323333133326
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass81 : PLift (vtest7 169909312 256 4096 precision81 = true) := ⟨by decide +kernel⟩
private theorem block81 : Covers 169909312 172006464 :=
  covers_seven 169909312 256 4096 precision81 (by decide) (by decide) pass81.down

private def precision82 : ℕ := 0x3514334322333232334324324232223243222332323236254423232234232453333232243245343443433323252522342243323422422323233366323634233445453423233343223333533353632352225232343324422324322362352534334234332243222452242422532322325132324422223233473424343223436234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass82 : PLift (vtest7 172006464 256 4096 precision82 = true) := ⟨by decide +kernel⟩
private theorem block82 : Covers 172006464 174103616 :=
  covers_seven 172006464 256 4096 precision82 (by decide) (by decide) pass82.down

private def precision83 : ℕ := 0x2433323235414324542322433436333422452223433152422334333532434242312332243323222232224524442322643323335442333242233233323335434432233343233233322214222423244522233244342242745225354434735231242525257334232333332433343432223333331433335334442244143333227323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass83 : PLift (vtest7 174103616 256 4096 precision83 = true) := ⟨by decide +kernel⟩
private theorem block83 : Covers 174103616 176200768 :=
  covers_seven 174103616 256 4096 precision83 (by decide) (by decide) pass83.down

private def precision84 : ℕ := 0x3323153244335324323622234434423423334224454433363242324263243233233233322232344333335326332432433224242442524332333432243233332323333232222343314333344232322323523334235223453353323223334252442333343423222533323322343242234433423443334421423235333442344322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass84 : PLift (vtest7 176200768 256 4096 precision84 = true) := ⟨by decide +kernel⟩
private theorem block84 : Covers 176200768 178297920 :=
  covers_seven 176200768 256 4096 precision84 (by decide) (by decide) pass84.down

private def precision85 : ℕ := 0x3484334233532343253233334224342333424242353333422333124321434322424653433444334232253244332244333443523224444353431222335243334335322443223332422332414335233224333523333442453335242433363332633433322364362433243343424442323342224212533433422224123244432343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass85 : PLift (vtest7 178297920 256 4096 precision85 = true) := ⟨by decide +kernel⟩
private theorem block85 : Covers 178297920 180395072 :=
  covers_seven 178297920 256 4096 precision85 (by decide) (by decide) pass85.down

private def precision86 : ℕ := 0x254422432331423232332325224264234832424224142362234325332435435322333322423421343322243332333423343344422324332223324132223233424332453443232323362226232c54422452312353334c322553433322433333233223264332332242341422423462332222332333324253323222434323234333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass86 : PLift (vtest7 180395072 256 4096 precision86 = true) := ⟨by decide +kernel⟩
private theorem block86 : Covers 180395072 182492224 :=
  covers_seven 180395072 256 4096 precision86 (by decide) (by decide) pass86.down

private def precision87 : ℕ := 0x3323653432442243435233242422233133334334342353544221254413325232459244233333342143222333422242444344226323223235434232322343224233335222433433433423324343254444224433233234144334334323323232323423253334242342354232223243333224242332372332344333322354343233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass87 : PLift (vtest7 182492224 256 4096 precision87 = true) := ⟨by decide +kernel⟩
private theorem block87 : Covers 182492224 184589376 :=
  covers_seven 182492224 256 4096 precision87 (by decide) (by decide) pass87.down

private def precision88 : ℕ := 0x3233353343334333234355353532523562342357453236332242323322334233443332333223352433534333444322433342222343345533224225233525454354235232354232243542342432433342233223422224332333232424441332232533422323135444223223432132434162232424254233333232233434264525
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass88 : PLift (vtest7 184589376 256 4096 precision88 = true) := ⟨by decide +kernel⟩
private theorem block88 : Covers 184589376 186686528 :=
  covers_seven 184589376 256 4096 precision88 (by decide) (by decide) pass88.down

private def precision89 : ℕ := 0x3234212233152124232426232333223323423323445234233233542232232434332342324433232334332423423944232224242234233234362255343232423332333323333322434423322223332331337323434343264332333233333524322344252224322232443425123234435324323422533333323434242435223335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass89 : PLift (vtest7 186686528 256 4096 precision89 = true) := ⟨by decide +kernel⟩
private theorem block89 : Covers 186686528 188783680 :=
  covers_seven 186686528 256 4096 precision89 (by decide) (by decide) pass89.down

private def precision90 : ℕ := 0x3252332323332434332334354946243533322333222534332242332323323226433343343333424243332542332433335132223422322244332343244353242333523333232223433441633324255323225232324224322343232324313634234332242332334343232424332334433234343433432323343433432241423233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass90 : PLift (vtest7 188783680 256 4096 precision90 = true) := ⟨by decide +kernel⟩
private theorem block90 : Covers 188783680 190880832 :=
  covers_seven 188783680 256 4096 precision90 (by decide) (by decide) pass90.down

private def precision91 : ℕ := 0x33652353434433322625342422324222333325343254233342232453422342333343322434323333353222331333433324423425235245453543232232633384342333333453233225224422443533323232235732342362225323432332334224322322322433535334423332345345344235342432447441b5233434233435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass91 : PLift (vtest7 190880832 256 4096 precision91 = true) := ⟨by decide +kernel⟩
private theorem block91 : Covers 190880832 192977984 :=
  covers_seven 190880832 256 4096 precision91 (by decide) (by decide) pass91.down

private def precision92 : ℕ := 0x2233442334233242232243525233244442425322222233324343623432243232223332324432535323244323124333533454442333342326333234433333352422333735443442322322423332324323333232232322333433432323344223326242225422242222222343223434433242542344335542434344342323332343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass92 : PLift (vtest7 192977984 256 4096 precision92 = true) := ⟨by decide +kernel⟩
private theorem block92 : Covers 192977984 195075136 :=
  covers_seven 192977984 256 4096 precision92 (by decide) (by decide) pass92.down

private def precision93 : ℕ := 0x2323142143233353324332333333423523323323422273234334333422333324352332332343542163234222222534233434335934356422332323232334344233244432332223323223423234453333533432323333322445133423423434323233423343532253553333222243343213333524444323354434233533372232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass93 : PLift (vtest7 195075136 256 4096 precision93 = true) := ⟨by decide +kernel⟩
private theorem block93 : Covers 195075136 197172288 :=
  covers_seven 195075136 256 4096 precision93 (by decide) (by decide) pass93.down

private def precision94 : ℕ := 0x3233234333632223232335233343433523222233453543233222223341334333344323134222133445322234332232513232342273533222364342433627224233345122212243232234233632325245424252243225233334342255432344232232543123232343264442233352443323222226333332234324333334322332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass94 : PLift (vtest7 197172288 256 4096 precision94 = true) := ⟨by decide +kernel⟩
private theorem block94 : Covers 197172288 199269440 :=
  covers_seven 197172288 256 4096 precision94 (by decide) (by decide) pass94.down

private def precision95 : ℕ := 0x4443525344232323432512323252536242233423234323432343363222323222333434325632333424334232247443333323232363323328124213312275243322423343345246264523223332323232223333224223232223243322342324234323233324233243423243323243532332232323323232424232324234232322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass95 : PLift (vtest7 199269440 256 4096 precision95 = true) := ⟨by decide +kernel⟩
private theorem block95 : Covers 199269440 201366592 :=
  covers_seven 199269440 256 4096 precision95 (by decide) (by decide) pass95.down

private def precision96 : ℕ := 0x2343323433233425422354453352384422333224335233463244333432444422323324434222424331322332264423333443323233254233233522234422233553332223324335231323333223333432221352335222363335434233433543443234324342423353233222532315222232344442364533232223322333323252
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass96 : PLift (vtest7 201366592 256 4096 precision96 = true) := ⟨by decide +kernel⟩
private theorem block96 : Covers 201366592 203463744 :=
  covers_seven 201366592 256 4096 precision96 (by decide) (by decide) pass96.down

private def precision97 : ℕ := 0x3237232443232354252323233433443225243332453322445232422242234264245323522225433324435333434222222323234334443322332344233533335231334242413333545332432426442443232344225323321323341632233423215353433223232443364345223243333434244612322242333443333323222422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass97 : PLift (vtest7 203463744 256 4096 precision97 = true) := ⟨by decide +kernel⟩
private theorem block97 : Covers 203463744 205560896 :=
  covers_seven 203463744 256 4096 precision97 (by decide) (by decide) pass97.down

private def precision98 : ℕ := 0x2542234324554333434225234224324122433235423322342244334343223243532425332322246232253326342224533453454234224236232332233232132323222223325343241232432335322532333334335212433333343243235352225524244125353432234333223532333323223244232533223532433354324324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass98 : PLift (vtest7 205560896 256 4096 precision98 = true) := ⟨by decide +kernel⟩
private theorem block98 : Covers 205560896 207658048 :=
  covers_seven 205560896 256 4096 precision98 (by decide) (by decide) pass98.down

private def precision99 : ℕ := 0x3222422432425332322333342743232322334344263432343434243254244322432422323325335243243522453432632342244433332354433322433433312344235323732232231532432243326423334234233322255326322233433322222323432327144257343425353323343243334266324224323433463222323234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass99 : PLift (vtest7 207658048 256 4096 precision99 = true) := ⟨by decide +kernel⟩
private theorem block99 : Covers 207658048 209755200 :=
  covers_seven 207658048 256 4096 precision99 (by decide) (by decide) pass99.down

private def precision100 : ℕ := 0x3243123233432233226333533462324433223263243434363234234332223333332343234223323233358443332233232353342532442334342333332424335345223322424233523423224452333333247234333233422443442334433223424433425133333322223324234232332222325232334234333133444233333233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass100 : PLift (vtest7 209755200 256 4096 precision100 = true) := ⟨by decide +kernel⟩
private theorem block100 : Covers 209755200 211852352 :=
  covers_seven 209755200 256 4096 precision100 (by decide) (by decide) pass100.down

private def precision101 : ℕ := 0x5263222332223352331223233233633233145433342243222134324343323334523243233334323612342432222313333242333323223233533243233334423132344225323334442242363322262342223222233323323252324233333244232483234334454334342433543753443255253333233232442322433244333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass101 : PLift (vtest7 211852352 256 4096 precision101 = true) := ⟨by decide +kernel⟩
private theorem block101 : Covers 211852352 213949504 :=
  covers_seven 211852352 256 4096 precision101 (by decide) (by decide) pass101.down

private def precision102 : ℕ := 0x2332333344335634321243312534342244233323225443333424453623452323323333433232234432453233233224434342222242543334224553252237222233333342343215522644343334333332475332333322431233334443423443232353242525252325224223333274434414224523234334244223222223324223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass102 : PLift (vtest7 213949504 256 4096 precision102 = true) := ⟨by decide +kernel⟩
private theorem block102 : Covers 213949504 216046656 :=
  covers_seven 213949504 256 4096 precision102 (by decide) (by decide) pass102.down

private def precision103 : ℕ := 0x2322332423223643433433334325221433212232442242232443354432231323443544232223233533322233645433323344324232432352332442231334332244432343334322232343533324343425446434336622533343224333232432233333353394332543242655216322323644333252343632635323443433633126
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass103 : PLift (vtest7 216046656 256 4096 precision103 = true) := ⟨by decide +kernel⟩
private theorem block103 : Covers 216046656 218143808 :=
  covers_seven 216046656 256 4096 precision103 (by decide) (by decide) pass103.down

private def precision104 : ℕ := 0x2325336233314443436345335335332224342332335466342443372222442344242321344223343327353332323335253243323333616233283334332532322334233442313324323523534255533424334435343234233243223422224233433342732243332234334532323344155353332123323213232333622326433323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass104 : PLift (vtest7 218143808 256 4096 precision104 = true) := ⟨by decide +kernel⟩
private theorem block104 : Covers 218143808 220240960 :=
  covers_seven 218143808 256 4096 precision104 (by decide) (by decide) pass104.down

private def precision105 : ℕ := 0x2622323363622331323322345333232424522333433322433653333462323323232334323226232322323323343236334334245238245445223453454323325234224234363253332322234223242423213325323332322323332443324347322225442233324222323333333332343232323434323342342331334313232334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass105 : PLift (vtest7 220240960 256 4096 precision105 = true) := ⟨by decide +kernel⟩
private theorem block105 : Covers 220240960 222338112 :=
  covers_seven 220240960 256 4096 precision105 (by decide) (by decide) pass105.down

private def precision106 : ℕ := 0x4224122423333435433334238342213343223424515243325233422324334323372732251333722233555223224223224322526335352333232322234224233274333247233345333344284222424353435232343232433224232623434454542333232332324223233145453232323633362324422324535254143234433323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass106 : PLift (vtest7 222338112 256 4096 precision106 = true) := ⟨by decide +kernel⟩
private theorem block106 : Covers 222338112 224435264 :=
  covers_seven 222338112 256 4096 precision106 (by decide) (by decide) pass106.down

private def precision107 : ℕ := 0x2323332332421522134332232232335322542223554223343333322232322423443452335331263226322222435331333452254447432253332144222333244242472334433224433314253332225324234323222442434323333322336633253342222333332434434233334324422232333622223323422447233236416242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass107 : PLift (vtest7 224435264 256 4096 precision107 = true) := ⟨by decide +kernel⟩
private theorem block107 : Covers 224435264 226532416 :=
  covers_seven 224435264 256 4096 precision107 (by decide) (by decide) pass107.down

private def precision108 : ℕ := 0x4333632324334423424235431244332543323123212243242124342333242254332234334322424331333332333423443335423223334432343522322344223332322332224652223432342242223243324142233423314332223365335533423222343333433325632223334224222433332432226323432442324543433342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass108 : PLift (vtest7 226532416 256 4096 precision108 = true) := ⟨by decide +kernel⟩
private theorem block108 : Covers 226532416 228629568 :=
  covers_seven 226532416 256 4096 precision108 (by decide) (by decide) pass108.down

private def precision109 : ℕ := 0x2223242333233233523333323342322323223225122232242322333233422323325332544239533243433334432234533234324443434233333323441343332232442622232423334242233423342232436434435325443243222234332343324224323333333323357474243244343432234422344222923254333454433322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass109 : PLift (vtest7 228629568 256 4096 precision109 = true) := ⟨by decide +kernel⟩
private theorem block109 : Covers 228629568 230726720 :=
  covers_seven 228629568 256 4096 precision109 (by decide) (by decide) pass109.down

private def precision110 : ℕ := 0x3223243362332434522325333332243243344542334243243242352452422532324333235442245225234233353434343421243222151223224422323432231234213323643225213352322242322332442433223523323462433425222344233443223353222433345244342735342315322222233434234333234223244544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass110 : PLift (vtest7 230726720 256 4096 precision110 = true) := ⟨by decide +kernel⟩
private theorem block110 : Covers 230726720 232823872 :=
  covers_seven 230726720 256 4096 precision110 (by decide) (by decide) pass110.down

private def precision111 : ℕ := 0x5344323524133333375331223432744134342332633323443323423232343232353232222222342424332243145432524332422424634253323242223333223233412221443222343233232323234234334123252322334533333433242234442423234433442233433341642222433224345212322333222323443525633273
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass111 : PLift (vtest7 232823872 256 4096 precision111 = true) := ⟨by decide +kernel⟩
private theorem block111 : Covers 232823872 234921024 :=
  covers_seven 232823872 256 4096 precision111 (by decide) (by decide) pass111.down

private def precision112 : ℕ := 0x3322573252323232445322342232323622543423226333333223233544423233434333323433223223323343333245334453224423344433424223263242354253633335232453321324323323352233243334332345224433333335233342323232334242333345424332242222432335354343152443322332342223233223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass112 : PLift (vtest7 234921024 256 4096 precision112 = true) := ⟨by decide +kernel⟩
private theorem block112 : Covers 234921024 237018176 :=
  covers_seven 234921024 256 4096 precision112 (by decide) (by decide) pass112.down

private def precision113 : ℕ := 0x2443334757234221323232322433333322312341445332439433233333432223344344333226335332323254332334321423413444543333344232325252453553233362422333421323223232324323324442332452362242333233354332434342223443222234332233144323575443422433342432423535424322352431
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass113 : PLift (vtest7 237018176 256 4096 precision113 = true) := ⟨by decide +kernel⟩
private theorem block113 : Covers 237018176 239115328 :=
  covers_seven 237018176 256 4096 precision113 (by decide) (by decide) pass113.down

private def precision114 : ℕ := 0x2233323353221333333454443323223222333524432433223433333223232452342433335122333342342233236443332633432333334533423443333332333422334433324344224232324332533324234242242343435443334324342223332324225232342322423423324232223322323643222453263234333323332343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass114 : PLift (vtest7 239115328 256 4096 precision114 = true) := ⟨by decide +kernel⟩
private theorem block114 : Covers 239115328 241212480 :=
  covers_seven 239115328 256 4096 precision114 (by decide) (by decide) pass114.down

private def precision115 : ℕ := 0x3473321432235224325634234433334323544333332343353422323524324234622243334533323463332234323346233332323232332624433232835333432322333234525433334324222332223342352242342223443252333223223454242323433443343344232333436343224453353233253223326322632533322334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass115 : PLift (vtest7 241212480 256 4096 precision115 = true) := ⟨by decide +kernel⟩
private theorem block115 : Covers 241212480 243309632 :=
  covers_seven 241212480 256 4096 precision115 (by decide) (by decide) pass115.down

private def precision116 : ℕ := 0x3324622523365222433334332354344322432323352333353334333365332323532324453333342332133327322434533242345324435443423232232333533322235345335452235433423313243344232373235423443322332333323224334444333373643363425543525324232463542222342422243221333432343233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass116 : PLift (vtest7 243309632 256 4096 precision116 = true) := ⟨by decide +kernel⟩
private theorem block116 : Covers 243309632 245406784 :=
  covers_seven 243309632 256 4096 precision116 (by decide) (by decide) pass116.down

private def precision117 : ℕ := 0x2312235333552244232252323333443523234343422222322322223445442434433334252532544242233423232242234443333246355263345243324263233225443431232432434243443433233243345422223221222552333333363442322233243332123442324323333324332232431333334433233622323334433443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass117 : PLift (vtest7 245406784 256 4096 precision117 = true) := ⟨by decide +kernel⟩
private theorem block117 : Covers 245406784 247503936 :=
  covers_seven 245406784 256 4096 precision117 (by decide) (by decide) pass117.down

private def precision118 : ℕ := 0x2322253333323434423422322432423332221333423253333333433323326263322333333234332233333433335432232534343342224333225134223334334243343452333112332333343331433322243343422252334324433624424423233333332443433334324353354432433541422336233322233632224234232323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass118 : PLift (vtest7 247503936 256 4096 precision118 = true) := ⟨by decide +kernel⟩
private theorem block118 : Covers 247503936 249601088 :=
  covers_seven 247503936 256 4096 precision118 (by decide) (by decide) pass118.down

private def precision119 : ℕ := 0x3414344462232322333333223353234432633333335433354433223242433332223223322235224323312732312234235424343123335334443322353423325334242332342233432234223324433323323343442334333922363431451233444324557332343222332142323234224334324233442343354343242322342324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass119 : PLift (vtest7 249601088 256 4096 precision119 = true) := ⟨by decide +kernel⟩
private theorem block119 : Covers 249601088 251698240 :=
  covers_seven 249601088 256 4096 precision119 (by decide) (by decide) pass119.down

private def precision120 : ℕ := 0x3332433222333343532314223223243223262345251352242534333323322144333226245222223252532334424424332245533334333334242222264332332443543435222222133333252335453224323523334345234341234422422722322332424323322324333573532242233253332441222231222442333421323352
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass120 : PLift (vtest7 251698240 256 4096 precision120 = true) := ⟨by decide +kernel⟩
private theorem block120 : Covers 251698240 253795392 :=
  covers_seven 251698240 256 4096 precision120 (by decide) (by decide) pass120.down

private def precision121 : ℕ := 0x2634433235232363433324443245422422253232235232434512245423213231442232322332224224543223342332333333433351224346332325343233132324233333343653333453342223325322424254333232253324332323333335325422347322324633323554123434342242343332353424342222323233432444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass121 : PLift (vtest7 253795392 256 4096 precision121 = true) := ⟨by decide +kernel⟩
private theorem block121 : Covers 253795392 255892544 :=
  covers_seven 253795392 256 4096 precision121 (by decide) (by decide) pass121.down

private def precision122 : ℕ := 0x3234424353443322234532333423535334534353532243334332533533325434533383443323422312532323425342346633424143426543374332354433323413243442352232323443433322433234343432463243233242243222222236334344246232344344322344233432322322234233244325432443423233252533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass122 : PLift (vtest7 255892544 256 4096 precision122 = true) := ⟨by decide +kernel⟩
private theorem block122 : Covers 255892544 257989696 :=
  covers_seven 255892544 256 4096 precision122 (by decide) (by decide) pass122.down

private def precision123 : ℕ := 0x3233532253232324234343242322233353432423223333231333354433423363653343333345333322233373223234433333222223323432224333233323323423235324332323243224423443223232343242435233242334322364332322226443623312422324333322132323343532534423225435332253331634243332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass123 : PLift (vtest7 257989696 256 4096 precision123 = true) := ⟨by decide +kernel⟩
private theorem block123 : Covers 257989696 260086848 :=
  covers_seven 257989696 256 4096 precision123 (by decide) (by decide) pass123.down

private def precision124 : ℕ := 0x4434335422255233331323422342642232434234322342323333243223542432322322332121233323324342323334231333522343237333322353331324322222442231332423243324352333233232344143523433233422345423324335322222234623332432334243433223242324343372212253322345232324244242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass124 : PLift (vtest7 260086848 256 4096 precision124 = true) := ⟨by decide +kernel⟩
private theorem block124 : Covers 260086848 262184000 :=
  covers_seven 260086848 256 4096 precision124 (by decide) (by decide) pass124.down

private def precision125 : ℕ := 0x3223344334423233323324333344253321234355333224234223232324233434424215412322372223424334225324244233233332322343243433322343223335242233244324433132533543233334323332232332324233443343334433331433522226342443234333425464454223363424324223255323223333262362
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass125 : PLift (vtest7 262184000 256 4096 precision125 = true) := ⟨by decide +kernel⟩
private theorem block125 : Covers 262184000 264281152 :=
  covers_seven 262184000 256 4096 precision125 (by decide) (by decide) pass125.down

private def precision126 : ℕ := 0x3223323233422324332253543623343223333332232236433422445434354333322233753342223434345312332242322422343542443253354353133422623332333244332335342223334234223253341334243333323255334232335323234445113435543323332312433424532423236333334323243213325232223244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass126 : PLift (vtest7 264281152 256 4096 precision126 = true) := ⟨by decide +kernel⟩
private theorem block126 : Covers 264281152 266378304 :=
  covers_seven 264281152 256 4096 precision126 (by decide) (by decide) pass126.down

private def precision127 : ℕ := 0x2322423242332433413223233323232232333223523333533333434321331434235553223335323222334325344332331243242353335523242335233344243332534432323353344342234353332343225243262432323534434246232334462323344422322243233322343323322322422233342232453325334326223444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass127 : PLift (vtest7 266378304 256 4096 precision127 = true) := ⟨by decide +kernel⟩
private theorem block127 : Covers 266378304 268475456 :=
  covers_seven 266378304 256 4096 precision127 (by decide) (by decide) pass127.down

private def precision128 : ℕ := 0x3422257342222322324332343323423432344442244322324431334444374423523232352535322342252333234224441532333543232432534433353334333225342452323223422222242324423423332324123923326334435342353323634235232432443543252333225332342442342222343335236432322222324442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass128 : PLift (vtest7 268475456 256 4096 precision128 = true) := ⟨by decide +kernel⟩
private theorem block128 : Covers 268475456 270572608 :=
  covers_seven 268475456 256 4096 precision128 (by decide) (by decide) pass128.down

private def precision129 : ℕ := 0x3433133323333332352342332322333243224323422322323333352352322332335335354333243224543322333223226433623223342443434232232522323243223323223331243522344335223234334233323344232222422222262423233244332343232243243412334421234232343333224435363423223232353223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass129 : PLift (vtest7 270572608 256 4096 precision129 = true) := ⟨by decide +kernel⟩
private theorem block129 : Covers 270572608 272669760 :=
  covers_seven 270572608 256 4096 precision129 (by decide) (by decide) pass129.down

private def precision130 : ℕ := 0x3433554232332343325542433233523332233413243232242532233363234236442442426355254325243256442333436322223126333433533334225441433233322324445342223343322222222345343223443235336332223342243328422222323523316232323663243433323334332514423344232333232434233233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass130 : PLift (vtest7 272669760 256 4096 precision130 = true) := ⟨by decide +kernel⟩
private theorem block130 : Covers 272669760 274766912 :=
  covers_seven 272669760 256 4096 precision130 (by decide) (by decide) pass130.down

private def precision131 : ℕ := 0x6422333222533333343323432325252534322222223225222442343325342231213432147212223356324444323242234342243423313444632225244432233324424434232433343223213334324342223333453232345343423223233322332242324342253432243532333323363332345323232422224344432322332334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass131 : PLift (vtest7 274766912 256 4096 precision131 = true) := ⟨by decide +kernel⟩
private theorem block131 : Covers 274766912 276864064 :=
  covers_seven 274766912 256 4096 precision131 (by decide) (by decide) pass131.down

private def precision132 : ℕ := 0x3221326323322422343233222333222223243622224343533224423226223422342223243232238334232323324342332142332422343323232222521433334433423532423234533433232123442625313323334254333633432132424332424325144232333352235462333323423335452423422243333333433333232232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass132 : PLift (vtest7 276864064 256 4096 precision132 = true) := ⟨by decide +kernel⟩
private theorem block132 : Covers 276864064 278961216 :=
  covers_seven 276864064 256 4096 precision132 (by decide) (by decide) pass132.down

private def precision133 : ℕ := 0x2353222325212332344232333443462823225236343133443235233223253542233233433323455733422434533333332233226322223542223333343362242332332432222522333252234453533343633456242432224432221434423444343323334334333332623432333353233333512333443233242552334144452324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass133 : PLift (vtest7 278961216 256 4096 precision133 = true) := ⟨by decide +kernel⟩
private theorem block133 : Covers 278961216 281058368 :=
  covers_seven 278961216 256 4096 precision133 (by decide) (by decide) pass133.down

private def precision134 : ℕ := 0x5226422522233352434353322522435322333237343624233223235332433236252344345322433344242332474324532143324533233335442343333348532335323344233234222235232332343433432233532132322322332355356434134322233322353433232263342382233333332224243323333422243324342213
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass134 : PLift (vtest7 281058368 256 4096 precision134 = true) := ⟨by decide +kernel⟩
private theorem block134 : Covers 281058368 283155520 :=
  covers_seven 281058368 256 4096 precision134 (by decide) (by decide) pass134.down

private def precision135 : ℕ := 0x3211243443524234425224333225232323324323434232323523332322333332544424533243225333223322242574224333223232432232423324232413122243563343246243323424434343632213534436313223323255234224323233323352224333333236575223334423228233322323231235432234432342322424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass135 : PLift (vtest7 283155520 256 4096 precision135 = true) := ⟨by decide +kernel⟩
private theorem block135 : Covers 283155520 285252672 :=
  covers_seven 283155520 256 4096 precision135 (by decide) (by decide) pass135.down

private def precision136 : ℕ := 0x3325363336333336233222344413223361333344423232344532124423323254352342423234223325333224243223524321332342444344243426233433436322262331134422322354324252233353253342343322623324422232242432433352343342623443342664354342625333332334223352352335232222243522
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass136 : PLift (vtest7 285252672 256 4096 precision136 = true) := ⟨by decide +kernel⟩
private theorem block136 : Covers 285252672 287349824 :=
  covers_seven 285252672 256 4096 precision136 (by decide) (by decide) pass136.down

private def precision137 : ℕ := 0x4332337332434223432323324233233324424334222334522222242222324434333644332323223343313355562322233322343234323365222334234743322543233333333122332452237243243733232332443423222333623332224333442442223332232332253334332226333422434342422312443542423522442263
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass137 : PLift (vtest7 287349824 256 4096 precision137 = true) := ⟨by decide +kernel⟩
private theorem block137 : Covers 287349824 289446976 :=
  covers_seven 287349824 256 4096 precision137 (by decide) (by decide) pass137.down

private def precision138 : ℕ := 0x4562243232322233435232224223223432432534343123333231312223543332333333232354323252443312322334332222333334334413324224353635233332424343323354222432334236333333332322234234425222462332534224434425244243354233243334833432232324331342333433341443324434433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass138 : PLift (vtest7 289446976 256 4096 precision138 = true) := ⟨by decide +kernel⟩
private theorem block138 : Covers 289446976 291544128 :=
  covers_seven 289446976 256 4096 precision138 (by decide) (by decide) pass138.down

private def precision139 : ℕ := 0x2432435323322234124322352434323323335343342213444432223363532352343535144332236432533324523435442232522333222324463434323423263222531434333242523333524449322343232324224333224334222332333332232335322273523435342342334235322423435243333324213233335245234323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass139 : PLift (vtest7 291544128 256 4096 precision139 = true) := ⟨by decide +kernel⟩
private theorem block139 : Covers 291544128 293641280 :=
  covers_seven 291544128 256 4096 precision139 (by decide) (by decide) pass139.down

private def precision140 : ℕ := 0x3443442423233254313334323323342543334234325343342432363322232233233343325233222223233324242443332433743333234222424331223423223333372222233323332432523433434423124343423332244323723342452243242232533333224223434133242333232423414342224233324433323234442443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass140 : PLift (vtest7 293641280 256 4096 precision140 = true) := ⟨by decide +kernel⟩
private theorem block140 : Covers 293641280 295738432 :=
  covers_seven 293641280 256 4096 precision140 (by decide) (by decide) pass140.down

private def precision141 : ℕ := 0x2322333444324333333634442434123124344245332343334622333323333223232212324445353324424222243634342333223344323324332244334332422423222332252333524323424332222633333243442222232453242422424233532233223427432342432222333334332334344334524364313333313222253533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass141 : PLift (vtest7 295738432 256 4096 precision141 = true) := ⟨by decide +kernel⟩
private theorem block141 : Covers 295738432 297835584 :=
  covers_seven 295738432 256 4096 precision141 (by decide) (by decide) pass141.down

private def precision142 : ℕ := 0x3232312335332324352432322334325343332534423332333324334322543332533343443323232324333223233232422242343423444334223234532323222444232322334324522123433332333223344635237335433523253434322261344233343433233624443254223433223424223223331322422432223441522335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass142 : PLift (vtest7 297835584 256 4096 precision142 = true) := ⟨by decide +kernel⟩
private theorem block142 : Covers 297835584 299932736 :=
  covers_seven 297835584 256 4096 precision142 (by decide) (by decide) pass142.down

private def precision143 : ℕ := 0x3322223322263426343233233222333413243433253542222332332322324322324345344353253352332324433234443233432333243324523325342352423333524343423432224322213423222242343221422443523324434122422233334222326255222274434425437322344232332374554243323333223451227342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass143 : PLift (vtest7 299932736 256 4096 precision143 = true) := ⟨by decide +kernel⟩
private theorem block143 : Covers 299932736 302029888 :=
  covers_seven 299932736 256 4096 precision143 (by decide) (by decide) pass143.down

private def precision144 : ℕ := 0x3724432333432352324522245344444322453424323353223124333324334233343432523341224323322453332443522543323333333433432324224342362235524423231552362315533643235323342442363265342435344225242133223323232342333332325423443343423343322333343322344435234333653343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass144 : PLift (vtest7 302029888 256 4096 precision144 = true) := ⟨by decide +kernel⟩
private theorem block144 : Covers 302029888 304127040 :=
  covers_seven 302029888 256 4096 precision144 (by decide) (by decide) pass144.down

private def precision145 : ℕ := 0x4331643332335343332553333443322432432373244322234344233223443314323336354443322232333322123333323434242343232223324343322332233411323333222433335224542334234462323235543252453233332222322325434443563233323233233324223235222333422443345344233343423232335323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass145 : PLift (vtest7 304127040 256 4096 precision145 = true) := ⟨by decide +kernel⟩
private theorem block145 : Covers 304127040 306224192 :=
  covers_seven 304127040 256 4096 precision145 (by decide) (by decide) pass145.down

private def precision146 : ℕ := 0x3334323443534543333424244253344422223323436253333333242335313423273432533234326443743542243342423326323234233432332434442323342221333423323322323331333543654333323433342333223252233233243323342334332233222324343324224322473532322333123223352643333342265333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass146 : PLift (vtest7 306224192 256 4096 precision146 = true) := ⟨by decide +kernel⟩
private theorem block146 : Covers 306224192 308321344 :=
  covers_seven 306224192 256 4096 precision146 (by decide) (by decide) pass146.down

private def precision147 : ℕ := 0x3332333322335335331233213322434232334332225233225324232523333432222335343227242322722333343332222244433323231322433332423324433323223323123242333343243342243333333227333424222334422326243244323533342626233322353334352434233333433434322443233234322634343322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass147 : PLift (vtest7 308321344 256 4096 precision147 = true) := ⟨by decide +kernel⟩
private theorem block147 : Covers 308321344 310418496 :=
  covers_seven 308321344 256 4096 precision147 (by decide) (by decide) pass147.down

private def precision148 : ℕ := 0x2232552333314623314273432422345322252344242333224422573553333333322322323434333233222242243424254321442352332545314322223434234222244543453345341242444521322232332533234223213242233523222333224632234314346333342325535345632343243333332423232234475433223224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass148 : PLift (vtest7 310418496 256 4096 precision148 = true) := ⟨by decide +kernel⟩
private theorem block148 : Covers 310418496 312515648 :=
  covers_seven 310418496 256 4096 precision148 (by decide) (by decide) pass148.down

private def precision149 : ℕ := 0x4234224536333224422233323343423442732333252333212432223323222433333332624132335222452334213433322332443232423243232234223233232315333333233342322432394522243325333432323345343322473246733242353333542242443552343523343323224223432443222332323412342533243523
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass149 : PLift (vtest7 312515648 256 4096 precision149 = true) := ⟨by decide +kernel⟩
private theorem block149 : Covers 312515648 314612800 :=
  covers_seven 312515648 256 4096 precision149 (by decide) (by decide) pass149.down

private def precision150 : ℕ := 0x2424536333323335334553332232523334233322223432444323323223153346324224453354343224433252345334356422222732233254224323332233332434232423435363233334523343332453545434244233342352245243333235332133353323324253334532334435343242454248423322744323321333231434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass150 : PLift (vtest7 314612800 256 4096 precision150 = true) := ⟨by decide +kernel⟩
private theorem block150 : Covers 314612800 316709952 :=
  covers_seven 314612800 256 4096 precision150 (by decide) (by decide) pass150.down

private def precision151 : ℕ := 0x2332333556234343344224453532543443633232325322332423453344233333343333433433492333222222542835333232323324212323523323433334334323132343433443233323434423322244335342223222231434234235313233224523233162223424422332243332523343323323233434152333423322323223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass151 : PLift (vtest7 316709952 256 4096 precision151 = true) := ⟨by decide +kernel⟩
private theorem block151 : Covers 316709952 318807104 :=
  covers_seven 316709952 256 4096 precision151 (by decide) (by decide) pass151.down

private def precision152 : ℕ := 0x4432223332332333422323642233334245422424352562232233284135133632145352422233424333242334423433337323653424324332343234233333331534324324222252232424352327223433332322332323423453263343232323343522672333344544432225332425433352333322222332324422335233533333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass152 : PLift (vtest7 318807104 256 4096 precision152 = true) := ⟨by decide +kernel⟩
private theorem block152 : Covers 318807104 320904256 :=
  covers_seven 318807104 256 4096 precision152 (by decide) (by decide) pass152.down

private def precision153 : ℕ := 0x3325242332325421234633334323222232333337342241322252445234573333322434233343333213421523354343242355223322332352342544334224434243223325346222232222233343253322242342223234322365335232322534322224423724324333324242235333435332334222343222442455234433333243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass153 : PLift (vtest7 320904256 256 4096 precision153 = true) := ⟨by decide +kernel⟩
private theorem block153 : Covers 320904256 323001408 :=
  covers_seven 320904256 256 4096 precision153 (by decide) (by decide) pass153.down

private def precision154 : ℕ := 0x3332523233321243354233222353223334342232412222533332442352223224232264313333423333344326233222333653333352233233422523233232326654234322433232332252233433224423433222222333223225233422253462224333223325253225223433244383232133233233323245353333423224343233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass154 : PLift (vtest7 323001408 256 4096 precision154 = true) := ⟨by decide +kernel⟩
private theorem block154 : Covers 323001408 325098560 :=
  covers_seven 323001408 256 4096 precision154 (by decide) (by decide) pass154.down

private def precision155 : ℕ := 0x2223333353422334331544333232324224373663262322432432243333364432234343434225245442643232232342532422233322533422232322243332435434233323422223222243474233222563244432433236625343342343244322352232233332234362233453433333332334323333444425423323534252234353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass155 : PLift (vtest7 325098560 256 4096 precision155 = true) := ⟨by decide +kernel⟩
private theorem block155 : Covers 325098560 327195712 :=
  covers_seven 325098560 256 4096 precision155 (by decide) (by decide) pass155.down

private def precision156 : ℕ := 0x4323333434234324435313523332355323334424312324352323343332225344332333235436324333332323323232332343564232322342323322283242242222233332443223353423342742332233335433243442432224432333255352434322242323332234555324522223213452443322222323234335223343342423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass156 : PLift (vtest7 327195712 256 4096 precision156 = true) := ⟨by decide +kernel⟩
private theorem block156 : Covers 327195712 329292864 :=
  covers_seven 327195712 256 4096 precision156 (by decide) (by decide) pass156.down

private def precision157 : ℕ := 0x5234333534423243643423533232324422223223542232423334323324233156453223334213433224435224343334323337232334343223433242624344234355223232423332232434433522444422344332313333423242332342232322232242433333353352233333343233622353322222224433245412553524235644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass157 : PLift (vtest7 329292864 256 4096 precision157 = true) := ⟨by decide +kernel⟩
private theorem block157 : Covers 329292864 331390016 :=
  covers_seven 329292864 256 4096 precision157 (by decide) (by decide) pass157.down

private def precision158 : ℕ := 0x3432223243433333233434434353223323624523423243423341245323233222351363443342233232533252242823334232434433243134233223523226233232233344433723346632344333323223344434344343334322222334423333342232335322324222223422223333242243333434253244434333234422323232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass158 : PLift (vtest7 331390016 256 4096 precision158 = true) := ⟨by decide +kernel⟩
private theorem block158 : Covers 331390016 333487168 :=
  covers_seven 331390016 256 4096 precision158 (by decide) (by decide) pass158.down

private def precision159 : ℕ := 0x4323456442532244424125443224423322445243243223343223335221443333142332344232332533443223334342442224232224225232233433334333324335344354333322234324332443323353322422232533333323443253243344152552422234331222342233443243332322324434354322434623144236223354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass159 : PLift (vtest7 333487168 256 4096 precision159 = true) := ⟨by decide +kernel⟩
private theorem block159 : Covers 333487168 335584320 :=
  covers_seven 333487168 256 4096 precision159 (by decide) (by decide) pass159.down

private def precision160 : ℕ := 0x3332253232352343252432332114325232332232443313533353223723323324523623452354222523323231432312124315545443233331263334343332453324242443464422333353244543263324333353354432424423332324353433313332243343321343233652434324223434252412322232346223223234433232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass160 : PLift (vtest7 335584320 256 4096 precision160 = true) := ⟨by decide +kernel⟩
private theorem block160 : Covers 335584320 337681472 :=
  covers_seven 335584320 256 4096 precision160 (by decide) (by decide) pass160.down

private def precision161 : ℕ := 0x3352522225242322332423322646233533232243525242323332524333533234333333534232326342233352323224423324363332333633234353232541436355326342833133233362333333432332424454424435224243323233223433323434735422332255243333423433443224332344222325332262253344333234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass161 : PLift (vtest7 337681472 256 4096 precision161 = true) := ⟨by decide +kernel⟩
private theorem block161 : Covers 337681472 339778624 :=
  covers_seven 337681472 256 4096 precision161 (by decide) (by decide) pass161.down

private def precision162 : ℕ := 0x2223443372324433244433323223232323233445244444333222233243343334242333333233322435344634233423333344324533433533222334453323223242334533232332235243423223253242232234242244425435233453232413143324223231625423342231343342322335242233322242432323323443343233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass162 : PLift (vtest7 339778624 256 4096 precision162 = true) := ⟨by decide +kernel⟩
private theorem block162 : Covers 339778624 341875776 :=
  covers_seven 339778624 256 4096 precision162 (by decide) (by decide) pass162.down

private def precision163 : ℕ := 0x2334223234353452332352323323334433353234242323322332222324434354232222332334224332853342232424434342534244331323223332323334924253434342353422333224323522423222233342344335632342353234422432335224223442332243253223432423335323553234233432232323434533332433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass163 : PLift (vtest7 341875776 256 4096 precision163 = true) := ⟨by decide +kernel⟩
private theorem block163 : Covers 341875776 343972928 :=
  covers_seven 341875776 256 4096 precision163 (by decide) (by decide) pass163.down

private def precision164 : ℕ := 0x3422333424233233432323422533424434312332235243353343234242332332333423232322232442542283343222231423432233633342263242322332532343543224444632322234333362433224432332224232255332523523313223222342413432344333423242233323323333224223345226327422232333323423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass164 : PLift (vtest7 343972928 256 4096 precision164 = true) := ⟨by decide +kernel⟩
private theorem block164 : Covers 343972928 346070080 :=
  covers_seven 343972928 256 4096 precision164 (by decide) (by decide) pass164.down

private def precision165 : ℕ := 0x2342334421335225414242335323322243333233343233333532534323252234332232533342234362433332243243213322222333134223224622423534343225324333223524455323423432432333235143244443325222424374242333224733323324544553243453323645254436433236333543232233232634624353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass165 : PLift (vtest7 346070080 256 4096 precision165 = true) := ⟨by decide +kernel⟩
private theorem block165 : Covers 346070080 348167232 :=
  covers_seven 346070080 256 4096 precision165 (by decide) (by decide) pass165.down

private def precision166 : ℕ := 0x4242233214333443231324213624333335342355242234334453445422352342333332322433532434343424444364234333254342343224333351233323232243433346242323343321132354325322543422322224323433433332325423234355423332333332245533244422422232433234223344344343232445422221
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass166 : PLift (vtest7 348167232 256 4096 precision166 = true) := ⟨by decide +kernel⟩
private theorem block166 : Covers 348167232 350264384 :=
  covers_seven 348167232 256 4096 precision166 (by decide) (by decide) pass166.down

private def precision167 : ℕ := 0x2362324432312542432233425333231325243233235323442233333254222346553432222443433234432323323531423254354534332423323352244233322222222333343332223233324433532344532323433543222324422233323426433532224333343422332333333334343435223223434324225323332232353723
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass167 : PLift (vtest7 350264384 256 4096 precision167 = true) := ⟨by decide +kernel⟩
private theorem block167 : Covers 350264384 352361536 :=
  covers_seven 350264384 256 4096 precision167 (by decide) (by decide) pass167.down

private def precision168 : ℕ := 0x4356234334622334233342243323234223322411425422524325322442333352323333442234322634334625423244234323333532333321343534443234235243222257322323423552524432534225433354324523224434532332542333322333324423432332223333232233254533342432332232344223234425224232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass168 : PLift (vtest7 352361536 256 4096 precision168 = true) := ⟨by decide +kernel⟩
private theorem block168 : Covers 352361536 354458688 :=
  covers_seven 352361536 256 4096 precision168 (by decide) (by decide) pass168.down

private def precision169 : ℕ := 0x3343323335222222244334322442433523243133344422252422322333134322244632433342332233632222334333544333433253435243531332544333324433135233323233333353232424335433333332233363435323235224323432432534342233323224353332724323254223542344435355434524344542532232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass169 : PLift (vtest7 354458688 256 4096 precision169 = true) := ⟨by decide +kernel⟩
private theorem block169 : Covers 354458688 356555840 :=
  covers_seven 354458688 256 4096 precision169 (by decide) (by decide) pass169.down

private def precision170 : ℕ := 0x393343234324222332323423553223522223223442353253323362222333533422323323243523322432333432332232232321325344333322524343132422223242234533132223333232142323224323a334344363533133323215542443224334222635362242223234334232324233333322232345244243342224422358
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass170 : PLift (vtest7 356555840 256 4096 precision170 = true) := ⟨by decide +kernel⟩
private theorem block170 : Covers 356555840 358652992 :=
  covers_seven 356555840 256 4096 precision170 (by decide) (by decide) pass170.down

private def precision171 : ℕ := 0x5356323533223323223333333353424344333232323432322352433333322263234342324424432423253234224323344532225352236323352423325323423243432422443324323233644232254324362423334322342351424343435333222332254533323333231932436213233433234354333342122234334333562332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass171 : PLift (vtest7 358652992 256 4096 precision171 = true) := ⟨by decide +kernel⟩
private theorem block171 : Covers 358652992 360750144 :=
  covers_seven 358652992 256 4096 precision171 (by decide) (by decide) pass171.down

private def precision172 : ℕ := 0x2322333333334346223222533233233453463254443223233432243363323513424353222253324224263232333243535522232233212323342322242242542444344282225122252342823234223332453353328332322523342224332232623443433223223443333322222234232264232243433432234233462334214333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass172 : PLift (vtest7 360750144 256 4096 precision172 = true) := ⟨by decide +kernel⟩
private theorem block172 : Covers 360750144 362847296 :=
  covers_seven 360750144 256 4096 precision172 (by decide) (by decide) pass172.down

private def precision173 : ℕ := 0x2333343434265232443322233423323429332353313223445223233344244213234223432243443243443363543424424232334334425323232423332142332233333333343253223623633235254233332233321242633484422332223343432221333135325343332344222223364622532743322333322333322444444332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass173 : PLift (vtest7 362847296 256 4096 precision173 = true) := ⟨by decide +kernel⟩
private theorem block173 : Covers 362847296 364944448 :=
  covers_seven 362847296 256 4096 precision173 (by decide) (by decide) pass173.down

private def precision174 : ℕ := 0x6333234263523442232333334321343533243363252322223632421213444523532333242244342233334322333344323742232545232444253232332353434223141233243223334332233532435423424333352522433232233333223121224232342455343143234432433523453242343232244342242522435333324322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass174 : PLift (vtest7 364944448 256 4096 precision174 = true) := ⟨by decide +kernel⟩
private theorem block174 : Covers 364944448 367041600 :=
  covers_seven 364944448 256 4096 precision174 (by decide) (by decide) pass174.down

private def precision175 : ℕ := 0x3342553333322224124442534533242523233242333234323425232313232223336223232322242224362322232432233222224233222226123332335534233232423233322232342344333234223242332242344333423226532433232322323335324624332322334334223332233443223234233436234223374423322534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass175 : PLift (vtest7 367041600 256 4096 precision175 = true) := ⟨by decide +kernel⟩
private theorem block175 : Covers 367041600 369138752 :=
  covers_seven 367041600 256 4096 precision175 (by decide) (by decide) pass175.down

private def precision176 : ℕ := 0x5434332524234342533433254433744435233332523333322234322423323343474243232623333522524233435521242322332333433432323254143253125322225223223245536323532556223334233323423233242232332322433453423437332243525421243433461422343422233333223356232333323232243334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass176 : PLift (vtest7 369138752 256 4096 precision176 = true) := ⟨by decide +kernel⟩
private theorem block176 : Covers 369138752 371235904 :=
  covers_seven 369138752 256 4096 precision176 (by decide) (by decide) pass176.down

private def precision177 : ℕ := 0x3435542222332322224323432544334433423522332332332532484242323213323232224233322221221232363352322224244331332221433333343232332212446222432232233333343323333322332333442345412332222443323373322531432322546323642144233323433233533234242223224233133223334325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass177 : PLift (vtest7 371235904 256 4096 precision177 = true) := ⟨by decide +kernel⟩
private theorem block177 : Covers 371235904 373333056 :=
  covers_seven 371235904 256 4096 precision177 (by decide) (by decide) pass177.down

private def precision178 : ℕ := 0x5342323254224323253453223225333244243533324254234533243322422354433334334232223544364224334433233333334323533233253421233422234223342523263322325324322233243332333437244433412543323232343223233222333355353334322332333832322342542323322362222342232242425353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass178 : PLift (vtest7 373333056 256 4096 precision178 = true) := ⟨by decide +kernel⟩
private theorem block178 : Covers 373333056 375430208 :=
  covers_seven 373333056 256 4096 precision178 (by decide) (by decide) pass178.down

private def precision179 : ℕ := 0x3325233243233342333412332214235543344253322522432325234332243223334522644343333342356254235233234253433414222522432231332342324344422542633332432234333432332223323324253332333232322235573233342323222123423432435232233261423334533433254332282322253224236312
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass179 : PLift (vtest7 375430208 256 4096 precision179 = true) := ⟨by decide +kernel⟩
private theorem block179 : Covers 375430208 377527360 :=
  covers_seven 375430208 256 4096 precision179 (by decide) (by decide) pass179.down

private def precision180 : ℕ := 0x2223233423223332445322362232324444233222432424322443323212432433522242335243366423342323322232323342335422223142222322322233323333323433342324324224222353462232433342323254335633224324233322342223536342234333234526323332355232233243324424434442233253322222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass180 : PLift (vtest7 377527360 256 4096 precision180 = true) := ⟨by decide +kernel⟩
private theorem block180 : Covers 377527360 379624512 :=
  covers_seven 377527360 256 4096 precision180 (by decide) (by decide) pass180.down

private def precision181 : ℕ := 0x3353434332242333272342123542442332432443222342232323344433312332344222523413222433253254342342334663234243334333254225632333322232372343224423433223332232323214435333337532233432224262423353235434432322223323422222344434542332432332335434324254243443432223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass181 : PLift (vtest7 379624512 256 4096 precision181 = true) := ⟨by decide +kernel⟩
private theorem block181 : Covers 379624512 381721664 :=
  covers_seven 379624512 256 4096 precision181 (by decide) (by decide) pass181.down

private def precision182 : ℕ := 0x2533426343343225343434245542323323424333443344322353242323222432343333233423524223244233242213234352423234342374443242334243452222333243353473234333363222233243333343242235323124333232222442133434334425352352232233432332343333426344233235434724245243533324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass182 : PLift (vtest7 381721664 256 4096 precision182 = true) := ⟨by decide +kernel⟩
private theorem block182 : Covers 381721664 383818816 :=
  covers_seven 381721664 256 4096 precision182 (by decide) (by decide) pass182.down

private def precision183 : ℕ := 0x2441432325234333433463243444336432223333445243322432263234654233442322334243224432444232444431243334434252233434233224343332352323252243343422342324325343314543333333432332424523423444364234221242534352322333334322533332433335223733533424454332542322335122
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass183 : PLift (vtest7 383818816 256 4096 precision183 = true) := ⟨by decide +kernel⟩
private theorem block183 : Covers 383818816 385915968 :=
  covers_seven 383818816 256 4096 precision183 (by decide) (by decide) pass183.down

private def precision184 : ℕ := 0x5322633442442723324222335443223252333222223323323335352332232323354233332346634554342633336433333622533325345733434332314324433334432333132243323234432242433333343422322233332123533363144222333523323243633642222323244333423243332742343343533432553332443324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass184 : PLift (vtest7 385915968 256 4096 precision184 = true) := ⟨by decide +kernel⟩
private theorem block184 : Covers 385915968 388013120 :=
  covers_seven 385915968 256 4096 precision184 (by decide) (by decide) pass184.down

private def precision185 : ℕ := 0x5321323233233543415532323333322444334542231353325332262334234322333332522234323234423432224133252321344222533224523323362222222334234332433733324424324324443332232222524333243334364422243523442223263232334235334422454433333332542424423233333132234332526333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass185 : PLift (vtest7 388013120 256 4096 precision185 = true) := ⟨by decide +kernel⟩
private theorem block185 : Covers 388013120 390110272 :=
  covers_seven 388013120 256 4096 precision185 (by decide) (by decide) pass185.down

private def precision186 : ℕ := 0x3363223425342233343343432222232373333433343232432242333434333334343434253242333522533344233433444327223234315332333352543322442335223323463522434543454426232533222232423445243542234232222434232221444333242326452331323323543322352333423234332232224443423542
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass186 : PLift (vtest7 390110272 256 4096 precision186 = true) := ⟨by decide +kernel⟩
private theorem block186 : Covers 390110272 392207424 :=
  covers_seven 390110272 256 4096 precision186 (by decide) (by decide) pass186.down

private def precision187 : ℕ := 0x1224422342322233333243423223355225222333332224433532323334233342423434433342274524253552323635323323122233333323433323252332352221333263132233443343343224215334344332254244244233623433243233341443343653322252463343333432234634336333441223543234333444354233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass187 : PLift (vtest7 392207424 256 4096 precision187 = true) := ⟨by decide +kernel⟩
private theorem block187 : Covers 392207424 394304576 :=
  covers_seven 392207424 256 4096 precision187 (by decide) (by decide) pass187.down

private def precision188 : ℕ := 0x2364233323333324332241332434323222333323233352333353233442332332322312234322321332333323432332262324322232522333322222334325223422322443432333232253324432224422343334443323323233224322224542377223273233234322335234322223243532433333633323322232342233334332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass188 : PLift (vtest7 394304576 256 4096 precision188 = true) := ⟨by decide +kernel⟩
private theorem block188 : Covers 394304576 396401728 :=
  covers_seven 394304576 256 4096 precision188 (by decide) (by decide) pass188.down

private def precision189 : ℕ := 0x5324341342231227234254644233322336343633332231224214334534434323343325442322323223222723337235234222233342433332544536224223234333333332233322433423333242234234423233234351432233413222323334232233344323443232313233323334443434233222424312234333334311323333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass189 : PLift (vtest7 396401728 256 4096 precision189 = true) := ⟨by decide +kernel⟩
private theorem block189 : Covers 396401728 398498880 :=
  covers_seven 396401728 256 4096 precision189 (by decide) (by decide) pass189.down

private def precision190 : ℕ := 0x2367363223333256322333342433432233435334342232332232332333623534334323335332232243344422334232432332533233425323424243332422322432533332253423233224442345232233234223323322333234233634334323253335343252222353334323333322623223343344343223544333453234233443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass190 : PLift (vtest7 398498880 256 4096 precision190 = true) := ⟨by decide +kernel⟩
private theorem block190 : Covers 398498880 400596032 :=
  covers_seven 398498880 256 4096 precision190 (by decide) (by decide) pass190.down

private def precision191 : ℕ := 0x4333353454363226332322222223345172423332226323344342322523334333232453433524423243124742233332242213423223541442343324343222222535423344323523234335442343223335332133322365433212333524346325312344242533244444342222354342344333235222454321243333322332343433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass191 : PLift (vtest7 400596032 256 4096 precision191 = true) := ⟨by decide +kernel⟩
private theorem block191 : Covers 400596032 402693184 :=
  covers_seven 400596032 256 4096 precision191 (by decide) (by decide) pass191.down

private def precision192 : ℕ := 0x2414233334432322175332594442433226213333345245344436423253313365344223232332232352432352234433254243475263524223522433474446343222333233233233532316223426323433253322632553434435332225442433233243332423442443323352223232273243422424237222333433143225223242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass192 : PLift (vtest7 402693184 256 4096 precision192 = true) := ⟨by decide +kernel⟩
private theorem block192 : Covers 402693184 404790336 :=
  covers_seven 402693184 256 4096 precision192 (by decide) (by decide) pass192.down

private def precision193 : ℕ := 0x4222644334232243233453454233353234324343323342323222247242523423433342544333343433332433222243334452322444644542335332335242434434255444422243332423322344444463262233337753223434373243622342434443532344334343333323536233234433323634434436444323235244433323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass193 : PLift (vtest7 404790336 256 4096 precision193 = true) := ⟨by decide +kernel⟩
private theorem block193 : Covers 404790336 406887488 :=
  covers_seven 404790336 256 4096 precision193 (by decide) (by decide) pass193.down

private def precision194 : ℕ := 0x4853333333422225343223843232434332233424443322231523435343242244443233433413332332343543323343324342425434333544832353325423342222222433233125233332422132322343322422239224343134332233433434432342234342225334322333331322333342234335423333534244623233522334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass194 : PLift (vtest7 406887488 256 4096 precision194 = true) := ⟨by decide +kernel⟩
private theorem block194 : Covers 406887488 408984640 :=
  covers_seven 406887488 256 4096 precision194 (by decide) (by decide) pass194.down

private def precision195 : ℕ := 0x2345233323134323535433323232352434353434334342322333423233344443334434533233333222222223423625224222513234334466244342323343524263224433234223222433534444542333533443243321432225322343342223223343333433325423444133422352322332433332423534432342532223222453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass195 : PLift (vtest7 408984640 256 4096 precision195 = true) := ⟨by decide +kernel⟩
private theorem block195 : Covers 408984640 411081792 :=
  covers_seven 408984640 256 4096 precision195 (by decide) (by decide) pass195.down

private def precision196 : ℕ := 0x4342323333343332342226123434733142313356324232224245332245222233433325342326322422143532323533333243232323234532342432522433222423344332332333234332342225434422334224232333323352343423523333323523343232333233233245333323335462433533632325343232324344232423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass196 : PLift (vtest7 411081792 256 4096 precision196 = true) := ⟨by decide +kernel⟩
private theorem block196 : Covers 411081792 413178944 :=
  covers_seven 411081792 256 4096 precision196 (by decide) (by decide) pass196.down

private def precision197 : ℕ := 0x3323434334324332342433433324226532432343433234323342334224443442242445824421225233342443323434142223342243332223222233336336343245232432323222322322434634543233353425332323232222433333322322345234223443223453224432324343332434343322223234353353423445354343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass197 : PLift (vtest7 413178944 256 4096 precision197 = true) := ⟨by decide +kernel⟩
private theorem block197 : Covers 413178944 415276096 :=
  covers_seven 413178944 256 4096 precision197 (by decide) (by decide) pass197.down

private def precision198 : ℕ := 0x3232364345323343445332332234333323329323432322343243252334323453232233534344333422324366524224423333354413444323333453233332441345334322352334432344336552234442433333445333623433413234536233352325343323322332242442222423335231222234223462134423248322323433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass198 : PLift (vtest7 415276096 256 4096 precision198 = true) := ⟨by decide +kernel⟩
private theorem block198 : Covers 415276096 417373248 :=
  covers_seven 415276096 256 4096 precision198 (by decide) (by decide) pass198.down

private def precision199 : ℕ := 0x1324342244224242223323423324443224242223624522232232423234336443124253233242322255233322223331222423322234222343322323442352323622333233232232224245234452225252333233333324323342222333332333324234332325333342332323333347552322423332521234242343362224324234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass199 : PLift (vtest7 417373248 256 4096 precision199 = true) := ⟨by decide +kernel⟩
private theorem block199 : Covers 417373248 419470400 :=
  covers_seven 417373248 256 4096 precision199 (by decide) (by decide) pass199.down

private def precision200 : ℕ := 0x3324444334225222532532333252223244322242444233333323243344232332323343321322233232444223433424343333233333532233224323422442412445322242343422322244234332242331223232353425434332343233345213333235533333734234332225433233323334332223333233544222332324433232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass200 : PLift (vtest7 419470400 256 4096 precision200 = true) := ⟨by decide +kernel⟩
private theorem block200 : Covers 419470400 421567552 :=
  covers_seven 419470400 256 4096 precision200 (by decide) (by decide) pass200.down

private def precision201 : ℕ := 0x3342323233444232324223332532343332223432253342335427332223332433323243244342522245433332343234434322325223537752433224234232437336424224332222334733543322223134635332233232343325322235434522424442333332343323343642432224433465233222253444342432342234323334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass201 : PLift (vtest7 421567552 256 4096 precision201 = true) := ⟨by decide +kernel⟩
private theorem block201 : Covers 421567552 423664704 :=
  covers_seven 421567552 256 4096 precision201 (by decide) (by decide) pass201.down

private def precision202 : ℕ := 0x3232532452443623322522343233355222323442243465242143344322223425231213323454143333332323423323343319233642525244233234223534333433222332333333334336332444343544422342336252224343543474433342332422432443323334422344333522443331344334234324332224332252243223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass202 : PLift (vtest7 423664704 256 4096 precision202 = true) := ⟨by decide +kernel⟩
private theorem block202 : Covers 423664704 425761856 :=
  covers_seven 423664704 256 4096 precision202 (by decide) (by decide) pass202.down

private def precision203 : ℕ := 0x3232532223332264422234334333232334232342234233323433333135453222333535335433245323142223423323332332234443543333554623224222272423324223323235333223234524433443343355232337222343423527443324347333363243323332432333363443323422332526544224232433323433233225
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass203 : PLift (vtest7 425761856 256 4096 precision203 = true) := ⟨by decide +kernel⟩
private theorem block203 : Covers 425761856 427859008 :=
  covers_seven 425761856 256 4096 precision203 (by decide) (by decide) pass203.down

private def precision204 : ℕ := 0x3235243233522332323235132343322232342134425333223233334643323333234225324223333323433353232443223333233242325323422232214323433234464323422333433224444324434235334345324232242243333252623622333232336333232357422352132353442343333222323232352324453435233342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass204 : PLift (vtest7 427859008 256 4096 precision204 = true) := ⟨by decide +kernel⟩
private theorem block204 : Covers 427859008 429956160 :=
  covers_seven 427859008 256 4096 precision204 (by decide) (by decide) pass204.down

private def precision205 : ℕ := 0x1323335243363223223322233253235322343343442525234343252243422224623633336332233253233353332333344153243223344432334224434222342442343334425323722422252232223543232254423552333233223333234433343422243334233312444344434234434333323352334344443462422123422532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass205 : PLift (vtest7 429956160 256 4096 precision205 = true) := ⟨by decide +kernel⟩
private theorem block205 : Covers 429956160 432053312 :=
  covers_seven 429956160 256 4096 precision205 (by decide) (by decide) pass205.down

private def precision206 : ℕ := 0x3332332324223435323326253431322236334434333432232322422233443334343232333422332323734422444234242233432312234443264722332432222242333423212444432413343443442343432352234332245345252314323324232265331243335324243323423232633222342443234324223522332343333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass206 : PLift (vtest7 432053312 256 4096 precision206 = true) := ⟨by decide +kernel⟩
private theorem block206 : Covers 432053312 434150464 :=
  covers_seven 432053312 256 4096 precision206 (by decide) (by decide) pass206.down

private def precision207 : ℕ := 0x2723232334123222234334333522323434222265343243222222432332324236232233333224323533326432224333332144343334342342342344334424622423333332342242443343343644433242327224324236433223323124224442433433525333223323212552223223221243322332234353223334332342433443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass207 : PLift (vtest7 434150464 256 4096 precision207 = true) := ⟨by decide +kernel⟩
private theorem block207 : Covers 434150464 436247616 :=
  covers_seven 434150464 256 4096 precision207 (by decide) (by decide) pass207.down

private def precision208 : ℕ := 0x3362523312343223244424341233225236421232233332235424444733243343223325325363223233243233331342423243242633323343323343363333433322322325342252322332324233352242343226423222623232532235222424333423323331321336143232353422622324223432423333234234323343524233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass208 : PLift (vtest7 436247616 256 4096 precision208 = true) := ⟨by decide +kernel⟩
private theorem block208 : Covers 436247616 438344768 :=
  covers_seven 436247616 256 4096 precision208 (by decide) (by decide) pass208.down

private def precision209 : ℕ := 0x2433333312242422433332352334324263333234345544334236235544322522633342343533222323523423332333432633445432333332235232342442652344234424434523223352253333443224422542344222333442224541435432234224532355441442332413422444322343433633534223451236233273342325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass209 : PLift (vtest7 438344768 256 4096 precision209 = true) := ⟨by decide +kernel⟩
private theorem block209 : Covers 438344768 440441920 :=
  covers_seven 438344768 256 4096 precision209 (by decide) (by decide) pass209.down

private def precision210 : ℕ := 0x2543522234332232263222327423443422342433343323322325223222233433235223432434332453232332331222232522232233523365433244224323232542323223223334224224433233342243224332223123332253333234424333332523453223332444332343242234434352332343323252333721232222322332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass210 : PLift (vtest7 440441920 256 4096 precision210 = true) := ⟨by decide +kernel⟩
private theorem block210 : Covers 440441920 442539072 :=
  covers_seven 440441920 256 4096 precision210 (by decide) (by decide) pass210.down

private def precision211 : ℕ := 0x2443324233744233424221243335322332324122335223324324252322332542333423123223343234322234433242133243223433262233243322253234222322423332345243223332226242342442333532324233434533445522433243322442454322322214432334323412342232342443222436633733254434224233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass211 : PLift (vtest7 442539072 256 4096 precision211 = true) := ⟨by decide +kernel⟩
private theorem block211 : Covers 442539072 444636224 :=
  covers_seven 442539072 256 4096 precision211 (by decide) (by decide) pass211.down

private def precision212 : ℕ := 0x3333233342554152223333323732444852223242334343224324335222246223334423212424545435343332222437353313334433223223323334333123242281323423222433235433323332244221342522245433635434224433224423235333333333242322535223533423224142434342223333223332242333322234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass212 : PLift (vtest7 444636224 256 4096 precision212 = true) := ⟨by decide +kernel⟩
private theorem block212 : Covers 444636224 446733376 :=
  covers_seven 444636224 256 4096 precision212 (by decide) (by decide) pass212.down

private def precision213 : ℕ := 0x2232232222334251523552434334343324323224332232244332423224432534342243332443442433322442331335323343242412235533234422231333312423423333414322454422424322242233323433342321342332253223335322233422222632224323223322332333232242323232524332433332422532447332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass213 : PLift (vtest7 446733376 256 4096 precision213 = true) := ⟨by decide +kernel⟩
private theorem block213 : Covers 446733376 448830528 :=
  covers_seven 446733376 256 4096 precision213 (by decide) (by decide) pass213.down

private def precision214 : ℕ := 0x3334243341343244333322243233335253513353433332352343235424244433462333332323432233224322332343323252425223442234242634333343443436435322842232524324323333336222322753233332433343223343524223243122323233342273253342322323242433322323433333236342342332332344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass214 : PLift (vtest7 448830528 256 4096 precision214 = true) := ⟨by decide +kernel⟩
private theorem block214 : Covers 448830528 450927680 :=
  covers_seven 448830528 256 4096 precision214 (by decide) (by decide) pass214.down

private def precision215 : ℕ := 0x3443333532343232322324324232153332424235232525423323432342332323432223232213232324343324353323233245432222223534333433222443432453233233234642233325522534324233345733324232232323222452222334343433345333342342334223332343332234227312233442253542231324232233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass215 : PLift (vtest7 450927680 256 4096 precision215 = true) := ⟨by decide +kernel⟩
private theorem block215 : Covers 450927680 453024832 :=
  covers_seven 450927680 256 4096 precision215 (by decide) (by decide) pass215.down

private def precision216 : ℕ := 0x3324142354355213232333343221222323443554342334332322332324533422422422323432523323225234333242252455342322324322432434233346233324232324423324223324442232432442634433433243354333231233433351322324233326422424334342322332423442433234244233533433342323322443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass216 : PLift (vtest7 453024832 256 4096 precision216 = true) := ⟨by decide +kernel⟩
private theorem block216 : Covers 453024832 455121984 :=
  covers_seven 453024832 256 4096 precision216 (by decide) (by decide) pass216.down

private def precision217 : ℕ := 0x444323332123562231333332332333332234422333332263354334233222343144233324243332332442222232333343323424343441336222333344324223322243323623553223333432243432233333243342234332233332433233433333424344431223443333b233322542231222322332532332262424342433233434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass217 : PLift (vtest7 455121984 256 4096 precision217 = true) := ⟨by decide +kernel⟩
private theorem block217 : Covers 455121984 457219136 :=
  covers_seven 455121984 256 4096 precision217 (by decide) (by decide) pass217.down

private def precision218 : ℕ := 0x2322424232422234232332261222334223322232332234352434334322431343345324332232242233232414333462342234523334423223247524322443643232444332334355326224225324224343324243332222333423322334322248442243232432234234243323233233253232532425223734234343351633244223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass218 : PLift (vtest7 457219136 256 4096 precision218 = true) := ⟨by decide +kernel⟩
private theorem block218 : Covers 457219136 459316288 :=
  covers_seven 457219136 256 4096 precision218 (by decide) (by decide) pass218.down

private def precision219 : ℕ := 0x5323363324224424322232232223353623534452242234343534332224333242436223232323233223343323232452334232634532223434423452232233234322743233243326422322536342264232413234333333333244624322232322423331322133422442222332333253333235223433322344224333342135732232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass219 : PLift (vtest7 459316288 256 4096 precision219 = true) := ⟨by decide +kernel⟩
private theorem block219 : Covers 459316288 461413440 :=
  covers_seven 459316288 256 4096 precision219 (by decide) (by decide) pass219.down

private def precision220 : ℕ := 0x3233532333424333222522422222213325242223524323232483224132433223423422363432232333322222322224442223231543432224436443233354333345452333313363322231422222233533225533424324244534342423144243232232134322333324344333321223243223444222234234474353333242245332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass220 : PLift (vtest7 461413440 256 4096 precision220 = true) := ⟨by decide +kernel⟩
private theorem block220 : Covers 461413440 463510592 :=
  covers_seven 461413440 256 4096 precision220 (by decide) (by decide) pass220.down

private def precision221 : ℕ := 0x4323332333333323232423233225445322232544323233235332323422244243332433263243433433413443233234334323343234432244232252332343323443443333322344343433433534354332134432534333633433245333332352333323313243443442321433323541333424244372315453352322245422442233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass221 : PLift (vtest7 463510592 256 4096 precision221 = true) := ⟨by decide +kernel⟩
private theorem block221 : Covers 463510592 465607744 :=
  covers_seven 463510592 256 4096 precision221 (by decide) (by decide) pass221.down

private def precision222 : ℕ := 0x4323333334332324432333433223332433434423322345222342323353334234232244534233233224342444222232435435233433235532323244222242343335443435454423262243223432112243332243234324332523533324323223213223223343224324633334343533224223323533743234345323132423332323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass222 : PLift (vtest7 465607744 256 4096 precision222 = true) := ⟨by decide +kernel⟩
private theorem block222 : Covers 465607744 467704896 :=
  covers_seven 465607744 256 4096 precision222 (by decide) (by decide) pass222.down

private def precision223 : ℕ := 0x3224443433522332643535441233234332543234244236424223332322333432423336543353322343242334344323134224322433233433324242433354233243232622732341323324332543613336334423243233355352323432333335343323332234323233224232222223352342434423343231432332434132342432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass223 : PLift (vtest7 467704896 256 4096 precision223 = true) := ⟨by decide +kernel⟩
private theorem block223 : Covers 467704896 469802048 :=
  covers_seven 467704896 256 4096 precision223 (by decide) (by decide) pass223.down

private def precision224 : ℕ := 0x4243452233342332233423235433132233221333433242322432343224332244344433233332322283226642232224424434343325224533332223232233334224244443323322332532432332233223135223335333335542332213233332323342334355245351434743235242232225233235333334223332233232332555
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass224 : PLift (vtest7 469802048 256 4096 precision224 = true) := ⟨by decide +kernel⟩
private theorem block224 : Covers 469802048 471899200 :=
  covers_seven 469802048 256 4096 precision224 (by decide) (by decide) pass224.down

private def precision225 : ℕ := 0x2452332232633224336224273332433334422323222423242444234422523324334432544334432423232333523433433242334223342323342222325223432354254333323323246422223332343243233232353453343233332323442543333232434333234222633342354442234264241423332643233332332424234532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass225 : PLift (vtest7 471899200 256 4096 precision225 = true) := ⟨by decide +kernel⟩
private theorem block225 : Covers 471899200 473996352 :=
  covers_seven 471899200 256 4096 precision225 (by decide) (by decide) pass225.down

private def precision226 : ℕ := 0x3342254434233424223353332332334423333723415325323236423561232322433344234344343432224253244332362323524324333434233223853235323232222232623323333323323234343332223362322533223353233242332323322334344322362433132433332323323422243433433344222323343432232433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass226 : PLift (vtest7 473996352 256 4096 precision226 = true) := ⟨by decide +kernel⟩
private theorem block226 : Covers 473996352 476093504 :=
  covers_seven 473996352 256 4096 precision226 (by decide) (by decide) pass226.down

private def precision227 : ℕ := 0x3263344335322323222332332324343322432322443233333232456432322443333423333444314223443332343223423334435235253322332334323233322622331232333333424224343335223233332224242532233242436341323242333343334235342346224342342343232543233422443232233334536332322234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass227 : PLift (vtest7 476093504 256 4096 precision227 = true) := ⟨by decide +kernel⟩
private theorem block227 : Covers 476093504 478190656 :=
  covers_seven 476093504 256 4096 precision227 (by decide) (by decide) pass227.down

private def precision228 : ℕ := 0x4365234243324433324434232333332343333123233224234224424323329333233222124323315323233534234324223322336244254534452223343354322413232234432234222433334332322362435444443343333422343233233243323333322241243442122424535264323333231222133333333542342533432232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass228 : PLift (vtest7 478190656 256 4096 precision228 = true) := ⟨by decide +kernel⟩
private theorem block228 : Covers 478190656 480287808 :=
  covers_seven 478190656 256 4096 precision228 (by decide) (by decide) pass228.down

private def precision229 : ℕ := 0x5342223434342423324232134232226252233353241334352214233422433322434432232334232523432323236343233543342242223232352423335534454324442232322333224246363244243233243342443222522232244432244333333233333332222342333342434342424362244323324373243338232322445333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass229 : PLift (vtest7 480287808 256 4096 precision229 = true) := ⟨by decide +kernel⟩
private theorem block229 : Covers 480287808 482384960 :=
  covers_seven 480287808 256 4096 precision229 (by decide) (by decide) pass229.down

private def precision230 : ℕ := 0x3322254434432423323333424323332243333245232222522223233333422221322133547322353532343353323422324223343224446134333223372222332423422323623232234332333434233343222423443242222233342314553332523533432333242233332222333244324633342422242222233232334233524224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass230 : PLift (vtest7 482384960 256 4096 precision230 = true) := ⟨by decide +kernel⟩
private theorem block230 : Covers 482384960 484482112 :=
  covers_seven 482384960 256 4096 precision230 (by decide) (by decide) pass230.down

private def precision231 : ℕ := 0x2223333333332441233326324342323223243452322522332432333223353323533333253142474332233224322344432323534232232443442223343322323433323333332333223233434218235432333343432563433233233222425254342233242233222343422452444223444334423422235244243323373253123353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass231 : PLift (vtest7 484482112 256 4096 precision231 = true) := ⟨by decide +kernel⟩
private theorem block231 : Covers 484482112 486579264 :=
  covers_seven 484482112 256 4096 precision231 (by decide) (by decide) pass231.down

private def precision232 : ℕ := 0x6462424332333254222233266333134324433243222344243252333333424445233243233222225263524323222343322237232434232332232343342532332242345215542432263233533232332232232232434413343332236323343423246233333425344323442223223423332341233333253143232321434323343343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass232 : PLift (vtest7 486579264 256 4096 precision232 = true) := ⟨by decide +kernel⟩
private theorem block232 : Covers 486579264 488676416 :=
  covers_seven 486579264 256 4096 precision232 (by decide) (by decide) pass232.down

private def precision233 : ℕ := 0x3414323333332232354424523422243324325233233342422325332332222343332232333325632333333332333235421447435232223533322532332233232224233312232633354222257134353235323423322333322233324336232333233423442353323333233332322313444343343633322433424323223312242333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass233 : PLift (vtest7 488676416 256 4096 precision233 = true) := ⟨by decide +kernel⟩
private theorem block233 : Covers 488676416 490773568 :=
  covers_seven 488676416 256 4096 precision233 (by decide) (by decide) pass233.down

private def precision234 : ℕ := 0x2442424423325433344233242233443444223244223323434353332443223433222133324333233321622353224322442233233324332232223754333333332335355224323232222362523422252352333154422525343323252532344342233333332422233235343743254324233532323323231222434232322623342323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass234 : PLift (vtest7 490773568 256 4096 precision234 = true) := ⟨by decide +kernel⟩
private theorem block234 : Covers 490773568 492870720 :=
  covers_seven 490773568 256 4096 precision234 (by decide) (by decide) pass234.down

private def precision235 : ℕ := 0x5234374423211323432315432423233234344241421732244222242225333443222235233433433223332534534354242345236237334222233433314342233344623334353232532234233322313223233252422234533343223335533234632324243224322433333323331244213223444234252443332343533224243342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass235 : PLift (vtest7 492870720 256 4096 precision235 = true) := ⟨by decide +kernel⟩
private theorem block235 : Covers 492870720 494967872 :=
  covers_seven 492870720 256 4096 precision235 (by decide) (by decide) pass235.down

private def precision236 : ℕ := 0x3452233333323224234335542335253343444333242242432222322323233232232453332432532435244324331332322245333332233232424422332233435322422222224233432334332322333443321433342333344323322242332243141442334354433323434433233233333243433233452322542252222433232443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass236 : PLift (vtest7 494967872 256 4096 precision236 = true) := ⟨by decide +kernel⟩
private theorem block236 : Covers 494967872 497065024 :=
  covers_seven 494967872 256 4096 precision236 (by decide) (by decide) pass236.down

private def precision237 : ℕ := 0x2323333333133742333434423343222233164232333537232423332433434353343253223234433232332344433223343233313432435234362253222543334335232333342244432313224234443243734352323423243342452242324322433243233233331332434222432333843332333334343222233252222323631332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass237 : PLift (vtest7 497065024 256 4096 precision237 = true) := ⟨by decide +kernel⟩
private theorem block237 : Covers 497065024 499162176 :=
  covers_seven 497065024 256 4096 precision237 (by decide) (by decide) pass237.down

private def precision238 : ℕ := 0x3243233342334422232644434444235423333223333323332323234354444442223134243432223334433433242434142443323323223232263454323322343242633423222232442522323433222333443323523233332424324324222343233332233332432223333332252334462432254423324233323133422252433223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass238 : PLift (vtest7 499162176 256 4096 precision238 = true) := ⟨by decide +kernel⟩
private theorem block238 : Covers 499162176 501259328 :=
  covers_seven 499162176 256 4096 precision238 (by decide) (by decide) pass238.down

private def precision239 : ℕ := 0x3254352232441242522422233233332233233353433323632314233454234524222332244322234246432333434435322533335233222223332223342436244432332453222342243533332432243334254233453333342342323432223253343223323424942333243333224543212223335223321262333523232432432353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass239 : PLift (vtest7 501259328 256 4096 precision239 = true) := ⟨by decide +kernel⟩
private theorem block239 : Covers 501259328 503356480 :=
  covers_seven 501259328 256 4096 precision239 (by decide) (by decide) pass239.down

private def precision240 : ℕ := 0x4354453344324232223333341234322332423442332342333433253241344333133423733523223441422233224322343333352222323243342242323334524343264324444222333323443423333234234242333234224224223322233242443345324332423233354634244362223463342231333233323242423234235322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass240 : PLift (vtest7 503356480 256 4096 precision240 = true) := ⟨by decide +kernel⟩
private theorem block240 : Covers 503356480 505453632 :=
  covers_seven 503356480 256 4096 precision240 (by decide) (by decide) pass240.down

private def precision241 : ℕ := 0x2263242322232324532342244433244343356223434253334362234453513332432342432533443324252342434233323224623333333342223134442332223552423223342333233223343352333345253144231442312543234332234243221324335214233336344253332432343323633324252222324233333522324522
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass241 : PLift (vtest7 505453632 256 4096 precision241 = true) := ⟨by decide +kernel⟩
private theorem block241 : Covers 505453632 507550784 :=
  covers_seven 505453632 256 4096 precision241 (by decide) (by decide) pass241.down

private def precision242 : ℕ := 0x3333523323331223424344223221443334232232222443343334334244252452333323223232333364322232444222235324334333353222342522232522335225542543332342334324233321534342223422234432233233253235323242453333244513534332324443324325322233234423333214222532314452325343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass242 : PLift (vtest7 507550784 256 4096 precision242 = true) := ⟨by decide +kernel⟩
private theorem block242 : Covers 507550784 509647936 :=
  covers_seven 507550784 256 4096 precision242 (by decide) (by decide) pass242.down

private def precision243 : ℕ := 0x3443433252264334413563441343532341332333432223232334432323132444332262333234823263422253221355223222312234243242333542333342632422333353233533232123532432422433323344633433223421212232354433322334233343342334364262332233334236424332334424536247343333222422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass243 : PLift (vtest7 509647936 256 4096 precision243 = true) := ⟨by decide +kernel⟩
private theorem block243 : Covers 509647936 511745088 :=
  covers_seven 509647936 256 4096 precision243 (by decide) (by decide) pass243.down

private def precision244 : ℕ := 0x3523643422334233223234243244223333346433424223522324324523333322222453323222333324243363423353244446223334342323344243242432354324423264433334324422332142345322422233323334333442234523333333333243223233254343232433633332333332523533332223343243343341313223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass244 : PLift (vtest7 511745088 256 4096 precision244 = true) := ⟨by decide +kernel⟩
private theorem block244 : Covers 511745088 513842240 :=
  covers_seven 511745088 256 4096 precision244 (by decide) (by decide) pass244.down

private def precision245 : ℕ := 0x4422343433632363333323433222142222322434345344322233532533342434433533322324323333224522333236344443326233523222334332532434325622323243332332234223232334323453434223425234222242423233333332332322334222245233422344233224243425433422221344414323343343351533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass245 : PLift (vtest7 513842240 256 4096 precision245 = true) := ⟨by decide +kernel⟩
private theorem block245 : Covers 513842240 515939392 :=
  covers_seven 513842240 256 4096 precision245 (by decide) (by decide) pass245.down

private def precision246 : ℕ := 0x1224345533323222433243333241235333332323523433222243333422522333335423223323322224332234384253347443233344323322333446422323334242373332334324322633233533233344423325542342332333332322343352432232434322443223345253424545322324332333235334333342323222532245
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass246 : PLift (vtest7 515939392 256 4096 precision246 = true) := ⟨by decide +kernel⟩
private theorem block246 : Covers 515939392 518036544 :=
  covers_seven 515939392 256 4096 precision246 (by decide) (by decide) pass246.down

private def precision247 : ℕ := 0x3843323333245335333343333334332623443225423223233222323344335812213233323333233243332322225322233423224142334253724243322633336237346222424446243332414242343525543624223242221423544433333334324233233444332343762232313434222226342364544222332224422221313425
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass247 : PLift (vtest7 518036544 256 4096 precision247 = true) := ⟨by decide +kernel⟩
private theorem block247 : Covers 518036544 520133696 :=
  covers_seven 518036544 256 4096 precision247 (by decide) (by decide) pass247.down

private def precision248 : ℕ := 0x2323463232243433533223423335254235322231252222333232323433226333323433343335363223422553423232232232523332222224334552332336623326324324242233333344434242532374423443353244243452224344252344322332422222323224323242323323423225324232643244322335242232323213
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass248 : PLift (vtest7 520133696 256 4096 precision248 = true) := ⟨by decide +kernel⟩
private theorem block248 : Covers 520133696 522230848 :=
  covers_seven 520133696 256 4096 precision248 (by decide) (by decide) pass248.down

private def precision249 : ℕ := 0x3432324332333328373122214334323223345223232233332332533422624333344324432442232444432643242332322442444233332322224542243322354322433233533322232253242432334333223312423242233342233455441252323232322332532363673523232233253323334322432424333223333442232234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass249 : PLift (vtest7 522230848 256 4096 precision249 = true) := ⟨by decide +kernel⟩
private theorem block249 : Covers 522230848 524328000 :=
  covers_seven 522230848 256 4096 precision249 (by decide) (by decide) pass249.down

private def precision250 : ℕ := 0x32233222333354453332433223522a3344443234244212234222226335435423313424414433353432234322321332343334643224383324253224524534233423233333343433235343322324322433346333443432336242422264253432233224323244524324342252356432233343237343243342254351234214243373
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass250 : PLift (vtest7 524328000 256 4096 precision250 = true) := ⟨by decide +kernel⟩
private theorem block250 : Covers 524328000 526425152 :=
  covers_seven 524328000 256 4096 precision250 (by decide) (by decide) pass250.down

private def precision251 : ℕ := 0x2322333522344233332333423334223233334233343234234323223242643322245223212223633224543332424632244522344384332434242131433222243363322341335342353432424324323243432222222235442433233243434442533233547243233323436253132633243334343234337324323233223222323334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass251 : PLift (vtest7 526425152 256 4096 precision251 = true) := ⟨by decide +kernel⟩
private theorem block251 : Covers 526425152 528522304 :=
  covers_seven 526425152 256 4096 precision251 (by decide) (by decide) pass251.down

private def precision252 : ℕ := 0x2332343326342442544323522422345422326238243534453334333234551435433573323331343343442234433533224233343432243244333342313423332334534222432344254323422322223432242423222213222323242253332323234424335432322353223423323342225243324233223333343243334323522223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass252 : PLift (vtest7 528522304 256 4096 precision252 = true) := ⟨by decide +kernel⟩
private theorem block252 : Covers 528522304 530619456 :=
  covers_seven 528522304 256 4096 precision252 (by decide) (by decide) pass252.down

private def precision253 : ℕ := 0x3323133432332243443353323432224224253433434333242332233333333332323324333233324443224234453643422145233454244223246244423323334443441223342423263334225332343342333443533333432424343222344222423336243353342242324643434622354333333323223233234442432322433225
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass253 : PLift (vtest7 530619456 256 4096 precision253 = true) := ⟨by decide +kernel⟩
private theorem block253 : Covers 530619456 532716608 :=
  covers_seven 530619456 256 4096 precision253 (by decide) (by decide) pass253.down

private def precision254 : ℕ := 0x2242331325324132622325222224434333454422343244432334333233632312234123822322233532243253433332326143433226334234233244325433233432234232223333422422243332263323632455373333332232332333334233233213322323344232424323322253231333223326523343332333342422123332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass254 : PLift (vtest7 532716608 256 4096 precision254 = true) := ⟨by decide +kernel⟩
private theorem block254 : Covers 532716608 534813760 :=
  covers_seven 532716608 256 4096 precision254 (by decide) (by decide) pass254.down

private def precision255 : ℕ := 0x4433223345354233343433323232433532333222231531434233324342265422233133432332243332433343343412322342232535334223324534233454224333333333634234222334423264233221325342532532342433263422421254422223244533273233343323434623332345221322444243242453337332332333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass255 : PLift (vtest7 534813760 256 4096 precision255 = true) := ⟨by decide +kernel⟩
private theorem block255 : Covers 534813760 536910912 :=
  covers_seven 534813760 256 4096 precision255 (by decide) (by decide) pass255.down

private def precision256 : ℕ := 0x3337223332333234323544552254322334435353423324222433524522324362122222224342323354423353332244522332433322342244342234333344233433331332122343524322344222232544343432322243333236223235423233434223223333324322332234254333243233323221343442233232324333324333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass256 : PLift (vtest7 536910912 256 4096 precision256 = true) := ⟨by decide +kernel⟩
private theorem block256 : Covers 536910912 539008064 :=
  covers_seven 536910912 256 4096 precision256 (by decide) (by decide) pass256.down

private def precision257 : ℕ := 0x4157224323242443334823232342423542323334243323333251343663432342334233424223352223355235733533243522432313224344223322233224344235422743222422335525352343633435244334233233544324333422533443325423222534334332433321133335243443544333324233324223232323232212
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass257 : PLift (vtest7 539008064 256 4096 precision257 = true) := ⟨by decide +kernel⟩
private theorem block257 : Covers 539008064 541105216 :=
  covers_seven 539008064 256 4096 precision257 (by decide) (by decide) pass257.down

private def precision258 : ℕ := 0x2242254233223333433333343433452223333224324432322334423433223323342333352442224333234352323332223733353134324324445163335332232224442343323224364233323432223434324533333422344252521423242257243324232444232244134233233433212322433232343332434343531332344333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass258 : PLift (vtest7 541105216 256 4096 precision258 = true) := ⟨by decide +kernel⟩
private theorem block258 : Covers 541105216 543202368 :=
  covers_seven 541105216 256 4096 precision258 (by decide) (by decide) pass258.down

private def precision259 : ℕ := 0x3423344622423532334322447222243244232132423533244333325325433342242342434545342343312332424333322335234552323333331144242522332323434333226322364344335341222322534431233333334332333343533443353235223353322353234333332323233332432325434543325535322431425242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass259 : PLift (vtest7 543202368 256 4096 precision259 = true) := ⟨by decide +kernel⟩
private theorem block259 : Covers 543202368 545299520 :=
  covers_seven 543202368 256 4096 precision259 (by decide) (by decide) pass259.down

private def precision260 : ℕ := 0x3243346233242421232254422342343452423253324323423522223332223324322332346133242534334333322225332422333363224332224234332332234332722342332343432334552524322344332333344342422534333332233224244343532334322444234223323337534225333632453332213332223432323143
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass260 : PLift (vtest7 545299520 256 4096 precision260 = true) := ⟨by decide +kernel⟩
private theorem block260 : Covers 545299520 547396672 :=
  covers_seven 545299520 256 4096 precision260 (by decide) (by decide) pass260.down

private def precision261 : ℕ := 0x4535245563334313243435432342323452525243324724444333323224432224423133332322264343533342545122242252523322233323233323223343323343334543232243234522222333263224314334232234224444544344332232254243354322222326332525232221223531223232125322434332244445322423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass261 : PLift (vtest7 547396672 256 4096 precision261 = true) := ⟨by decide +kernel⟩
private theorem block261 : Covers 547396672 549493824 :=
  covers_seven 547396672 256 4096 precision261 (by decide) (by decide) pass261.down

private def precision262 : ℕ := 0x3423424232343244422424522334435242433242442152223434222443333322332322343322334334224332233333324321344332234433223342434322323224245528333443535424324263142432533232364341335232344232263323445136323442334343222334533224422222353343469232353334223342342432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass262 : PLift (vtest7 549493824 256 4096 precision262 = true) := ⟨by decide +kernel⟩
private theorem block262 : Covers 549493824 551590976 :=
  covers_seven 549493824 256 4096 precision262 (by decide) (by decide) pass262.down

private def precision263 : ℕ := 0x3236243552323243443422232232233273223222524244232523335233232244524333342324432443333322233312232344232444422224432544324334233223423436354333523234313325453133343332322234422333355332342333222323432235433244233444323543243434534233143224324242272364243442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass263 : PLift (vtest7 551590976 256 4096 precision263 = true) := ⟨by decide +kernel⟩
private theorem block263 : Covers 551590976 553688128 :=
  covers_seven 551590976 256 4096 precision263 (by decide) (by decide) pass263.down

private def precision264 : ℕ := 0x2323242534432322222332233326232331323434382433543242243324242232242324243343424234322333322453342241433133323328243422423222333323422338255541223443532323532532353241124323353323243343422323433324333343244323431242423322545333322342223442323524233223332233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass264 : PLift (vtest7 553688128 256 4096 precision264 = true) := ⟨by decide +kernel⟩
private theorem block264 : Covers 553688128 555785280 :=
  covers_seven 553688128 256 4096 precision264 (by decide) (by decide) pass264.down

private def precision265 : ℕ := 0x2522432233333243434233323456343253424322233234332434233343442322536442232253332223232424333223326424633463223235343332332443432322324242422244333245334323323232223223533434245332243424532223432423433622243332243323422333423513423433454223334233444333334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass265 : PLift (vtest7 555785280 256 4096 precision265 = true) := ⟨by decide +kernel⟩
private theorem block265 : Covers 555785280 557882432 :=
  covers_seven 555785280 256 4096 precision265 (by decide) (by decide) pass265.down

private def precision266 : ℕ := 0x5243234323424332335212334433233425223321332433446235344723326224333233233333225442344333334263324233344422123254344343223264533223222322323234432232332633353232544444332322332755332433433523355343233534222335522343522223412322432233233233222143434223353242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass266 : PLift (vtest7 557882432 256 4096 precision266 = true) := ⟨by decide +kernel⟩
private theorem block266 : Covers 557882432 559979584 :=
  covers_seven 557882432 256 4096 precision266 (by decide) (by decide) pass266.down

private def precision267 : ℕ := 0x4432292243223422322346233232222423533434233332343223234333322343333322223223322325243332222434332343233335223423243422425414432333132642333442422332344233232326323343434722224323424543536322322222323234341223454423434265252244222343333324123444342332453232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass267 : PLift (vtest7 559979584 256 4096 precision267 = true) := ⟨by decide +kernel⟩
private theorem block267 : Covers 559979584 562076736 :=
  covers_seven 559979584 256 4096 precision267 (by decide) (by decide) pass267.down

private def precision268 : ℕ := 0x2215413333323242443223323344253333223322233223322222324422335233452332434332453324223242433433233333232333432223332226622234235313233333422534433442323433345332234215442331323223222343221363327133333224434434335323243424343643272254253422224325323342433224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass268 : PLift (vtest7 562076736 256 4096 precision268 = true) := ⟨by decide +kernel⟩
private theorem block268 : Covers 562076736 564173888 :=
  covers_seven 562076736 256 4096 precision268 (by decide) (by decide) pass268.down

private def precision269 : ℕ := 0x4333541323332324233432342143323323252433322343423225533352224526222334423245543334443323444224123242544222233433233235344222334623132435333222223332423364233231363342437326423424434242243223223423321332334232343442524323332232132343235333334323454344334554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass269 : PLift (vtest7 564173888 256 4096 precision269 = true) := ⟨by decide +kernel⟩
private theorem block269 : Covers 564173888 566271040 :=
  covers_seven 564173888 256 4096 precision269 (by decide) (by decide) pass269.down

private def precision270 : ℕ := 0x2543533524322532423544424124322243242233332232333333354241223532323333422323224332533334352232225222423431352734234322234523222343344334222342262333256232343223443243214453334432222342423224222252224324355444353332326344322222223323333233222322222235434444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass270 : PLift (vtest7 566271040 256 4096 precision270 = true) := ⟨by decide +kernel⟩
private theorem block270 : Covers 566271040 568368192 :=
  covers_seven 566271040 256 4096 precision270 (by decide) (by decide) pass270.down

private def precision271 : ℕ := 0x3332332424232224433344432322544252233333342445343322743324241223333234433423335352542225242433235224323445233235233225332232453523432324422232244342244323323333323223443343222334264233243632233222222232132154244443433434324223332334234223333333323322424663
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass271 : PLift (vtest7 568368192 256 4096 precision271 = true) := ⟨by decide +kernel⟩
private theorem block271 : Covers 568368192 570465344 :=
  covers_seven 568368192 256 4096 precision271 (by decide) (by decide) pass271.down

private def precision272 : ℕ := 0x3422223333352432234338254225224642323332323314433222322232433244334323224233343343323222432223233444522432312223432154632234225543255253433244264234433533243443333333223253224233322532434552122424322253134322332343342432235433333433433342422343233255232424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass272 : PLift (vtest7 570465344 256 4096 precision272 = true) := ⟨by decide +kernel⟩
private theorem block272 : Covers 570465344 572562496 :=
  covers_seven 570465344 256 4096 precision272 (by decide) (by decide) pass272.down

private def precision273 : ℕ := 0x2235453232242325434322352132322434232353434442433322323432233463224152543234543232324243325354322454325332431323234434332434232337232224334243334233123422523433233234142322323324344335333222333324422325545333232246233233245323423373324222322224423333333242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass273 : PLift (vtest7 572562496 256 4096 precision273 = true) := ⟨by decide +kernel⟩
private theorem block273 : Covers 572562496 574659648 :=
  covers_seven 572562496 256 4096 precision273 (by decide) (by decide) pass273.down

private def precision274 : ℕ := 0x3333352824323542125232242342332413335223342233422442352225336434333733322133225213322263234223335332333333114442443224226433322422233334233344233334423244234363334223243432445523422424342333233333232334223233333234233633233432425323333232243324343344233524
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass274 : PLift (vtest7 574659648 256 4096 precision274 = true) := ⟨by decide +kernel⟩
private theorem block274 : Covers 574659648 576756800 :=
  covers_seven 574659648 256 4096 precision274 (by decide) (by decide) pass274.down

private def precision275 : ℕ := 0x3333542323226222323224423444324232224344343323347232453333333552323332332332622323423245224232332333434234422414433353223633443432234423533541453222332333333223122435442344325236422223234422534254333374442234223222534322323243233333255222523352233353331345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass275 : PLift (vtest7 576756800 256 4096 precision275 = true) := ⟨by decide +kernel⟩
private theorem block275 : Covers 576756800 578853952 :=
  covers_seven 576756800 256 4096 precision275 (by decide) (by decide) pass275.down

private def precision276 : ℕ := 0x4432654433433223144344233442443234233322243344252334425442324222572253343323225413124633233233443343423324432223452433323323434452433224326232332533422354334223524432243222324332432235313222533424334438323124235422233223432225323554323456322233215342234433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass276 : PLift (vtest7 578853952 256 4096 precision276 = true) := ⟨by decide +kernel⟩
private theorem block276 : Covers 578853952 580951104 :=
  covers_seven 578853952 256 4096 precision276 (by decide) (by decide) pass276.down

private def precision277 : ℕ := 0x3224332344335434232222233252232332422242325545234434523332432333443253314322415322913733333426284236232422533533734226333133433532442333722413444233542332142222522242234454437323224422325322352334332422244523242224232423332422232232234524522432215322233324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass277 : PLift (vtest7 580951104 256 4096 precision277 = true) := ⟨by decide +kernel⟩
private theorem block277 : Covers 580951104 583048256 :=
  covers_seven 580951104 256 4096 precision277 (by decide) (by decide) pass277.down

private def precision278 : ℕ := 0x4423223343532332434134352432323322322233234425323432232433343413133352341143233353323432532322333235335354242332332223322322334332353323524444343322334235237234423323334553453222225734223451574443222233335432643432343342344323242343333244334352323443533244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass278 : PLift (vtest7 583048256 256 4096 precision278 = true) := ⟨by decide +kernel⟩
private theorem block278 : Covers 583048256 585145408 :=
  covers_seven 583048256 256 4096 precision278 (by decide) (by decide) pass278.down

private def precision279 : ℕ := 0x3221233322322125432323233952222744237335333362344334433242432253323343435324244226333342243322323332433433334834523332332433442422223222423243324336423423424533432433333322233232232222243322453332333322433323353452223525352462231424332434253343322343262143
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass279 : PLift (vtest7 585145408 256 4096 precision279 = true) := ⟨by decide +kernel⟩
private theorem block279 : Covers 585145408 587242560 :=
  covers_seven 585145408 256 4096 precision279 (by decide) (by decide) pass279.down

private def precision280 : ℕ := 0x3333243356322532424232233324333333344544332442223343363342346224444343222343243334222322233333354343224463532534231333332233324223332232223223244545232353323224535333333243313332343252332332433334222344355322333643452433422253233434424444236533332343341523
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass280 : PLift (vtest7 587242560 256 4096 precision280 = true) := ⟨by decide +kernel⟩
private theorem block280 : Covers 587242560 589339712 :=
  covers_seven 587242560 256 4096 precision280 (by decide) (by decide) pass280.down

private def precision281 : ℕ := 0x4323333334433423334535433343322321232323333245433325343432255323422324523533333233323332333443222223243332332322552363422331333445251323534444232234332443453232532333443532233333232342134542233223212422434332342122334464225352464333222323231343332342213423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass281 : PLift (vtest7 589339712 256 4096 precision281 = true) := ⟨by decide +kernel⟩
private theorem block281 : Covers 589339712 591436864 :=
  covers_seven 589339712 256 4096 precision281 (by decide) (by decide) pass281.down

private def precision282 : ℕ := 0x1342242246344452342427234323336223133222233432433353322234253225213343225334224232233253335323222266422242332543242233434333532433233223323332523232323833523222324213243433534462344254332332434332232232332224344234233323244333422324344243343234233332244423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass282 : PLift (vtest7 591436864 256 4096 precision282 = true) := ⟨by decide +kernel⟩
private theorem block282 : Covers 591436864 593534016 :=
  covers_seven 591436864 256 4096 precision282 (by decide) (by decide) pass282.down

private def precision283 : ℕ := 0x4222236245233263532233223333434342322353433233242333212333253322442142434245335342433233423222224242363453252422224241346374422222342212223332366224224224452234436234345424343324333343534256422623362142432234232233335332343223443523224233224234322334233332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass283 : PLift (vtest7 593534016 256 4096 precision283 = true) := ⟨by decide +kernel⟩
private theorem block283 : Covers 593534016 595631168 :=
  covers_seven 593534016 256 4096 precision283 (by decide) (by decide) pass283.down

private def precision284 : ℕ := 0x3332423353323242344724342243233334233324634332232223322342332372743444332343243223323333422333333434435242243233333333444224332526236253433422442322133444343132235226333232252349444323332243243332432452324223234333526223322332233243323434234354232333323323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass284 : PLift (vtest7 595631168 256 4096 precision284 = true) := ⟨by decide +kernel⟩
private theorem block284 : Covers 595631168 597728320 :=
  covers_seven 595631168 256 4096 precision284 (by decide) (by decide) pass284.down

private def precision285 : ℕ := 0x5424223433223222443333242334445333223243333233323453433252224223423435422444324332324235333322533335454343333223333324334233442242634532233324233222223322323433333522422533534353324222442234243243343223432424422322323552334341233422335322342241332563333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass285 : PLift (vtest7 597728320 256 4096 precision285 = true) := ⟨by decide +kernel⟩
private theorem block285 : Covers 597728320 599825472 :=
  covers_seven 597728320 256 4096 precision285 (by decide) (by decide) pass285.down

private def precision286 : ℕ := 0x6423323323243432323322532353322343223324243253332322333432323433324422533312223123244223233462212223443213224232334232323222433353233332333232334323243434422222453232443345332223223342252443526353324444223314236445323224345333324324233425234232341322334234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass286 : PLift (vtest7 599825472 256 4096 precision286 = true) := ⟨by decide +kernel⟩
private theorem block286 : Covers 599825472 601922624 :=
  covers_seven 599825472 256 4096 precision286 (by decide) (by decide) pass286.down

private def precision287 : ℕ := 0x3233353333433223222443333234434343333243152522543425233333234342422224334442334226234343523553336232623234134224225223332346232222323244333323223244457322137432542243323453432754325322223343333523334234524623333234324234132423433243353443221334542422342433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass287 : PLift (vtest7 601922624 256 4096 precision287 = true) := ⟨by decide +kernel⟩
private theorem block287 : Covers 601922624 604019776 :=
  covers_seven 601922624 256 4096 precision287 (by decide) (by decide) pass287.down

private def precision288 : ℕ := 0x4232333224431233332232423331234122332133552332661332346343532322334233432223282332243535331223442232736343344222433643244242234332233232333424353224323242223224323324133324333323444422324322332343312434334333425323324322533322343223332222421242332622433433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass288 : PLift (vtest7 604019776 256 4096 precision288 = true) := ⟨by decide +kernel⟩
private theorem block288 : Covers 604019776 606116928 :=
  covers_seven 604019776 256 4096 precision288 (by decide) (by decide) pass288.down

private def precision289 : ℕ := 0x2443352232332343332333355234346523453225322234335234253342333223422323436224333245322222522344543432334242431243333232232223333221322234232333332442334523343343324122433264334432322524332333234222424233423242225132133231333232331324436343323223124533424354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass289 : PLift (vtest7 606116928 256 4096 precision289 = true) := ⟨by decide +kernel⟩
private theorem block289 : Covers 606116928 608214080 :=
  covers_seven 606116928 256 4096 precision289 (by decide) (by decide) pass289.down

private def precision290 : ℕ := 0x5313423235333333363232223223431643523322352364443212433533334734233125235254232222232322132523432434432326223332334324326333524223225343333333425225444332332334332334423352422332152353422333153324242232252212432632233342232232425423342334322322441234333332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass290 : PLift (vtest7 608214080 256 4096 precision290 = true) := ⟨by decide +kernel⟩
private theorem block290 : Covers 608214080 610311232 :=
  covers_seven 608214080 256 4096 precision290 (by decide) (by decide) pass290.down

private def precision291 : ℕ := 0x3353424222235532233432125313335223213353242454523622322434332333323323323442232345262333235233422222332532335323343323234233333342222322243244233324345343233343323222442323332222533225352124433232344334343422333232343232533423434334432234223333337333333421
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass291 : PLift (vtest7 610311232 256 4096 precision291 = true) := ⟨by decide +kernel⟩
private theorem block291 : Covers 610311232 612408384 :=
  covers_seven 610311232 256 4096 precision291 (by decide) (by decide) pass291.down

private def precision292 : ℕ := 0x4423234435333334224223443334442322236463625623232329333343435533333532324224442314323332332563423443522431432323333553533422344224332153243222333244233322333322441333242342232444223333233244234134335332222235332243333222234223133125443425234233232322222333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass292 : PLift (vtest7 612408384 256 4096 precision292 = true) := ⟨by decide +kernel⟩
private theorem block292 : Covers 612408384 614505536 :=
  covers_seven 612408384 256 4096 precision292 (by decide) (by decide) pass292.down

private def precision293 : ℕ := 0x3442233225323322343332442224632442335443523444213435234423533224322426433353332332234332325633444343233342346334223333222542345353443252223328326333233232332452222243333432324334133632233364433333322339334333443253333353235322343434242333333421543453333332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass293 : PLift (vtest7 614505536 256 4096 precision293 = true) := ⟨by decide +kernel⟩
private theorem block293 : Covers 614505536 616602688 :=
  covers_seven 614505536 256 4096 precision293 (by decide) (by decide) pass293.down

private def precision294 : ℕ := 0x8232212422424242324322424364243233132434434233345322323234343332444233333323234433322322231223633332454623232223353432323443323232324224332583332243335524243232533332323432332323232552435222333332233333253243235244323332233223333242433324324222336243434333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass294 : PLift (vtest7 616602688 256 4096 precision294 = true) := ⟨by decide +kernel⟩
private theorem block294 : Covers 616602688 618699840 :=
  covers_seven 616602688 256 4096 precision294 (by decide) (by decide) pass294.down

private def precision295 : ℕ := 0x3631255233241432343333334532334225533232342332223323244334222334422331313225375332526333424333543434334233223323352333352332253425443332323223342243342354322132234223234272422221243333423533324533322233422324433334332223243233442221434433423326434542222313
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass295 : PLift (vtest7 618699840 256 4096 precision295 = true) := ⟨by decide +kernel⟩
private theorem block295 : Covers 618699840 620796992 :=
  covers_seven 618699840 256 4096 precision295 (by decide) (by decide) pass295.down

private def precision296 : ℕ := 0x4223344222235334333235232633335223326224233223336223234243435334523354343434443232352323223332223324524332324334236232332243253243232232554235134322333226333323441223235353244252522353345322424333235443234452232323334235334323353322333235132365532224543233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass296 : PLift (vtest7 620796992 256 4096 precision296 = true) := ⟨by decide +kernel⟩
private theorem block296 : Covers 620796992 622894144 :=
  covers_seven 620796992 256 4096 precision296 (by decide) (by decide) pass296.down

private def precision297 : ℕ := 0x2232345232242254323324341434242323334234333333423642345221523632134532543244333453633323344364233364245532233224324322544321336242443334332232334422131323434232334232432335443323223242343433374223352333342242133263324254234232222343334333323223223414425233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass297 : PLift (vtest7 622894144 256 4096 precision297 = true) := ⟨by decide +kernel⟩
private theorem block297 : Covers 622894144 624991296 :=
  covers_seven 622894144 256 4096 precision297 (by decide) (by decide) pass297.down

private def precision298 : ℕ := 0x3332334424333412223432223524325233242222444334314234533343444231332443348323622423423234333344422322232224223574332424423253243342422333333233413325245434523544341135333422432433322224242324433242232231532443322322233337322332323343433323234322332344232322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass298 : PLift (vtest7 624991296 256 4096 precision298 = true) := ⟨by decide +kernel⟩
private theorem block298 : Covers 624991296 627088448 :=
  covers_seven 624991296 256 4096 precision298 (by decide) (by decide) pass298.down

private def precision299 : ℕ := 0x3223133432233143224332222335222624333243332434453352223417444343223423344523342223243433293512453533233323232222343333344622433433442242243433242523223522232334345324332232424522353323733232824333442438322444325335433244534332332453223332532232326323343252
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass299 : PLift (vtest7 627088448 256 4096 precision299 = true) := ⟨by decide +kernel⟩
private theorem block299 : Covers 627088448 629185600 :=
  covers_seven 627088448 256 4096 precision299 (by decide) (by decide) pass299.down

private def precision300 : ℕ := 0x4323124322353353322543223362353423344224312322434333542222333223332223432343433243222314231332421232335243233323132233344213534334343333232231233423562253313333512223433353532244323342233133323432424334333533342322234232342333264333343134322552123223354336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass300 : PLift (vtest7 629185600 256 4096 precision300 = true) := ⟨by decide +kernel⟩
private theorem block300 : Covers 629185600 631282752 :=
  covers_seven 629185600 256 4096 precision300 (by decide) (by decide) pass300.down

private def precision301 : ℕ := 0x4354326644345462235344332432233324623263253345532222243414225462323425333433355423333423446252343433323542332533632442433231525333363323423443233322643433454223542233342444264243353533233323132323323263122223232232424523333322153233325353425335453232512332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass301 : PLift (vtest7 631282752 256 4096 precision301 = true) := ⟨by decide +kernel⟩
private theorem block301 : Covers 631282752 633379904 :=
  covers_seven 631282752 256 4096 precision301 (by decide) (by decide) pass301.down

private def precision302 : ℕ := 0x2323327144323526335263133532435423223313132654226233234333234434224333332424332322324224232324334222344333322335464332534224122224322424343323433232252332444423542322323333452232423522535123442222425334242333333222233432222346133323214423122334435444322232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass302 : PLift (vtest7 633379904 256 4096 precision302 = true) := ⟨by decide +kernel⟩
private theorem block302 : Covers 633379904 635477056 :=
  covers_seven 633379904 256 4096 precision302 (by decide) (by decide) pass302.down

private def precision303 : ℕ := 0x43542244342423323323435352323343324533433451323243252324333334463332323433333224323423442233365323223244344422453232433324322234223355445221232333434232243332324325243543323322532a6233423223233223423234422523443633343442143422223242226253323233632433122223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass303 : PLift (vtest7 635477056 256 4096 precision303 = true) := ⟨by decide +kernel⟩
private theorem block303 : Covers 635477056 637574208 :=
  covers_seven 635477056 256 4096 precision303 (by decide) (by decide) pass303.down

private def precision304 : ℕ := 0x2245544333163343232346343222433334324443222233232442443323232234334253231234233313343523322363423224622352336252335227135632323324425253343434224433634432263322344232343424254342233454332323454433343323323132433442233332322325442222245435342353216242333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass304 : PLift (vtest7 637574208 256 4096 precision304 = true) := ⟨by decide +kernel⟩
private theorem block304 : Covers 637574208 639671360 :=
  covers_seven 637574208 256 4096 precision304 (by decide) (by decide) pass304.down

private def precision305 : ℕ := 0x3333222324242332333435322222223232333322442433234242232242233225334525423244333223332324421333233333443222333353332323253332343332233634223313244334423433546333224453342323332442534333432322223432234224223335533444442234363352436333433424423332333225244432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass305 : PLift (vtest7 639671360 256 4096 precision305 = true) := ⟨by decide +kernel⟩
private theorem block305 : Covers 639671360 641768512 :=
  covers_seven 639671360 256 4096 precision305 (by decide) (by decide) pass305.down

private def precision306 : ℕ := 0x2442343442322322254332136423332323323232423224333242333252433534243223443324322453343433243225321423242223443423224322223332414336244342326442543224444334334333222324322544333425424321122223144423632423323533342322222325342242234343223233335325324223424346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass306 : PLift (vtest7 641768512 256 4096 precision306 = true) := ⟨by decide +kernel⟩
private theorem block306 : Covers 641768512 643865664 :=
  covers_seven 641768512 256 4096 precision306 (by decide) (by decide) pass306.down

private def precision307 : ℕ := 0x3423134433312246423451225343333432324334332422223263223332332347234332122433462333223444343545253423412434234233534435323442324333343234222423224343222324343232145232463423232423321443332243222233342252625333435422333422233432335234322433414332564222343314
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass307 : PLift (vtest7 643865664 256 4096 precision307 = true) := ⟨by decide +kernel⟩
private theorem block307 : Covers 643865664 645962816 :=
  covers_seven 643865664 256 4096 precision307 (by decide) (by decide) pass307.down

private def precision308 : ℕ := 0x4423223222344423342435323343225352242333422361233223263523433334344334324235222733363342224233633342432332433322233334322432412213454234742235333322243233242333332433232432432223325233223323433435312252353333222243262333522433233322223325533443322234334346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass308 : PLift (vtest7 645962816 256 4096 precision308 = true) := ⟨by decide +kernel⟩
private theorem block308 : Covers 645962816 648059968 :=
  covers_seven 645962816 256 4096 precision308 (by decide) (by decide) pass308.down

private def precision309 : ℕ := 0x3542233323652333343244443524323435165345434233334223322353234325533332334233332443334421334122234253453324433233226433424312334314433323343233435235235422232232331353433523335633223522333223643243233252223314234332323312443342432533233324422323332241432333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass309 : PLift (vtest7 648059968 256 4096 precision309 = true) := ⟨by decide +kernel⟩
private theorem block309 : Covers 648059968 650157120 :=
  covers_seven 648059968 256 4096 precision309 (by decide) (by decide) pass309.down

private def precision310 : ℕ := 0x2234324233335245332333225223335343443345322312623352333334323332222334213134244452523224343524232233324322433223255343433333323433333421334332254543323334435533324326333232343334544333232344252243422523232325245323423342445323342343423331233223354223323233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass310 : PLift (vtest7 650157120 256 4096 precision310 = true) := ⟨by decide +kernel⟩
private theorem block310 : Covers 650157120 652254272 :=
  covers_seven 650157120 256 4096 precision310 (by decide) (by decide) pass310.down

private def precision311 : ℕ := 0x3344343532132372433334333364224544145433324433321233533333453643443332334323432334322424353337232232332327522332332232334322233232222424222624244253433232444523352322342223353223343134133334341233333323334624323343332224233223431423232322232442242333332533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass311 : PLift (vtest7 652254272 256 4096 precision311 = true) := ⟨by decide +kernel⟩
private theorem block311 : Covers 652254272 654351424 :=
  covers_seven 652254272 256 4096 precision311 (by decide) (by decide) pass311.down

private def precision312 : ℕ := 0x4336333542342252243443242223233442443322443332242433424435223324452244323332223435233233335422346232332332233334232323233244343532314543342422332334324422354323343522223243443344323443372332235233343342232523325312333334442432244542552222423244333336223344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass312 : PLift (vtest7 654351424 256 4096 precision312 = true) := ⟨by decide +kernel⟩
private theorem block312 : Covers 654351424 656448576 :=
  covers_seven 654351424 256 4096 precision312 (by decide) (by decide) pass312.down

private def precision313 : ℕ := 0x2432126532223442223234143232322433233223433422332234233332323333433432333321332232222324243533222233423334423332225432244222562833323215434653334333434424233323334245324333242332323325235233234234334323244322652424243533235234333262432333453232122434224342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass313 : PLift (vtest7 656448576 256 4096 precision313 = true) := ⟨by decide +kernel⟩
private theorem block313 : Covers 656448576 658545728 :=
  covers_seven 656448576 256 4096 precision313 (by decide) (by decide) pass313.down

private def precision314 : ℕ := 0x4323433333224433422233424215234433642323433315353534233233243232232343242473232322525143541335233332222334353432445333323243622222323233543423334223422324443363338243333213332424342322222424444242423233263322434323342333334544423435232423555354424232332333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass314 : PLift (vtest7 658545728 256 4096 precision314 = true) := ⟨by decide +kernel⟩
private theorem block314 : Covers 658545728 660642880 :=
  covers_seven 658545728 256 4096 precision314 (by decide) (by decide) pass314.down

private def precision315 : ℕ := 0x2325234232323323375323443242142343234234422353524323535337323232323223622232453322333232432234234324132334432243534333334333434334323233224223333352542442233223233432323225334234343231443234242533524342343234414224335436342442522622222242422435233233233442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass315 : PLift (vtest7 660642880 256 4096 precision315 = true) := ⟨by decide +kernel⟩
private theorem block315 : Covers 660642880 662740032 :=
  covers_seven 660642880 256 4096 precision315 (by decide) (by decide) pass315.down

private def precision316 : ℕ := 0x5623442434243263322333323442433425234324334336321322243764233443223333533225544235343232322312433443444822433263343233223223432343133345446442333234334533142225334342424322652333242332343322223443333433233424342233352432423433332323532423223323535343242553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass316 : PLift (vtest7 662740032 256 4096 precision316 = true) := ⟨by decide +kernel⟩
private theorem block316 : Covers 662740032 664837184 :=
  covers_seven 662740032 256 4096 precision316 (by decide) (by decide) pass316.down

private def precision317 : ℕ := 0x2231323342344432522334233353223242254223443222222532525424443234344332624342433342223633344334684252324342464344322244221344332233333364533352422562335333433431343673322323252322223322332444234233722322232223332334555225533233333533133233324324223222333342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass317 : PLift (vtest7 664837184 256 4096 precision317 = true) := ⟨by decide +kernel⟩
private theorem block317 : Covers 664837184 666934336 :=
  covers_seven 664837184 256 4096 precision317 (by decide) (by decide) pass317.down

private def precision318 : ℕ := 0x3333242433224534442444333525232223352433543322245343334523222223432235235322533233243413422235241342434443333335324333233443523433423334514452632443331333443424343433234242323233433332332335333426224633234533332222134324343322323334354322225233223453232243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass318 : PLift (vtest7 666934336 256 4096 precision318 = true) := ⟨by decide +kernel⟩
private theorem block318 : Covers 666934336 669031488 :=
  covers_seven 666934336 256 4096 precision318 (by decide) (by decide) pass318.down

private def precision319 : ℕ := 0x3234234522242423532542463323234342333233342224433332245533233434445352332452433212443525343223542223353331423632445335333232355322463252243322223224232323232222332342254233242655243222235333343322243423333232323335232445224374232223233533334332233444332323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass319 : PLift (vtest7 669031488 256 4096 precision319 = true) := ⟨by decide +kernel⟩
private theorem block319 : Covers 669031488 671128640 :=
  covers_seven 669031488 256 4096 precision319 (by decide) (by decide) pass319.down

private def precision320 : ℕ := 0x2222233334342534224243321222224442224242545252742523423322445426622233344443222422333344333323342234222322322322224323236244233213233234133262334842423244323343244433335333342434263223233143345544325322532531333326447223422422244323342233353122325533323423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass320 : PLift (vtest7 671128640 256 4096 precision320 = true) := ⟨by decide +kernel⟩
private theorem block320 : Covers 671128640 673225792 :=
  covers_seven 671128640 256 4096 precision320 (by decide) (by decide) pass320.down

private def precision321 : ℕ := 0x2234224335444343433322224432432332222323333332313225434323323223423324234335223232232323343333213425224335322433534433343373233323334333322224533422425224422632643434343233234334314322233225235436223333313422653343415423343222248323222423442222334422433492
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass321 : PLift (vtest7 673225792 256 4096 precision321 = true) := ⟨by decide +kernel⟩
private theorem block321 : Covers 673225792 675322944 :=
  covers_seven 673225792 256 4096 precision321 (by decide) (by decide) pass321.down

private def precision322 : ℕ := 0x3334422454532233322432432243233242233223323228352262234523423235342433333333443244224223342233421243243342432432243132435222323221332332333535525333222223243462242323232224223335353322234335333133232325333333223334333343222261324322324322433123324532435342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass322 : PLift (vtest7 675322944 256 4096 precision322 = true) := ⟨by decide +kernel⟩
private theorem block322 : Covers 675322944 677420096 :=
  covers_seven 675322944 256 4096 precision322 (by decide) (by decide) pass322.down

private def precision323 : ℕ := 0x4333842222523244344422232323252233242323433235323223322316232431233533423434312342433235345446222325322232233323233333352322524332323422523334213722312323234432233432465455234323331323433334333433432334333133334222233323435224341244334452422342332423323433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass323 : PLift (vtest7 677420096 256 4096 precision323 = true) := ⟨by decide +kernel⟩
private theorem block323 : Covers 677420096 679517248 :=
  covers_seven 677420096 256 4096 precision323 (by decide) (by decide) pass323.down

private def precision324 : ℕ := 0x3323325233213433124332222343222323342432333332222332323325343222333436352633334522342223273522233233245224543322232343433573434332313354253334342434234344221324222322221335262341323322553253134234233324444362234433234224443423324323332442224253233234434326
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass324 : PLift (vtest7 679517248 256 4096 precision324 = true) := ⟨by decide +kernel⟩
private theorem block324 : Covers 679517248 681614400 :=
  covers_seven 679517248 256 4096 precision324 (by decide) (by decide) pass324.down

private def precision325 : ℕ := 0x33252323234354224332232332254a2324344363233242222534143334333236312343322426322442313523222433332232224536532335523335338334423345232335233543322443113433454226412222422332223313243233234223332223433322243333333334342333245252433434334242325434523333443264
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass325 : PLift (vtest7 681614400 256 4096 precision325 = true) := ⟨by decide +kernel⟩
private theorem block325 : Covers 681614400 683711552 :=
  covers_seven 681614400 256 4096 precision325 (by decide) (by decide) pass325.down

private def precision326 : ℕ := 0x2223233322334434253413333335232244554322354233325332344242244232452322333633133622342425332433342252323342742432443232333523233343342423323232333345225543223322543344433223323332331323332312542222333434342323235333323343324234342315442335325423223434322423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass326 : PLift (vtest7 683711552 256 4096 precision326 = true) := ⟨by decide +kernel⟩
private theorem block326 : Covers 683711552 685808704 :=
  covers_seven 683711552 256 4096 precision326 (by decide) (by decide) pass326.down

private def precision327 : ℕ := 0x3233323522242235244233443342322335325234534343232332223423449353422235333242333433232332322324324224424323535332343123241323452273323331323432333235232132234425422323222334332223233223324333342357244424333343323323441234221352323542422243233443343222443332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass327 : PLift (vtest7 685808704 256 4096 precision327 = true) := ⟨by decide +kernel⟩
private theorem block327 : Covers 685808704 687905856 :=
  covers_seven 685808704 256 4096 precision327 (by decide) (by decide) pass327.down

private def precision328 : ℕ := 0x2334333253235322324331265424223432433243422533222335334534434232334225664223343223333634223244323322443232432244332142323333343222332332332522543234333324522352323433253223222323232334433322242322322243233323333332324225333334335223332422233342452336243232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass328 : PLift (vtest7 687905856 256 4096 precision328 = true) := ⟨by decide +kernel⟩
private theorem block328 : Covers 687905856 690003008 :=
  covers_seven 687905856 256 4096 precision328 (by decide) (by decide) pass328.down

private def precision329 : ℕ := 0x3524334222333322222363424442422232234243323232532333843432333322424433334262343222423333244433333425233434324434236434333342452252243222422241643344352324236432422332333226223221234232234242233332133333333435435334323422223323223324343234231233353322343223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass329 : PLift (vtest7 690003008 256 4096 precision329 = true) := ⟨by decide +kernel⟩
private theorem block329 : Covers 690003008 692100160 :=
  covers_seven 690003008 256 4096 precision329 (by decide) (by decide) pass329.down

private def precision330 : ℕ := 0x3233442334433435533334334334333343124343222334424324543133432322224343232223434334333233523632333223342242632222533331422333224333372253324423232222234443234333241423232323353522543423123232326353545425232343423324533452242223232342424342332332243452253226
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass330 : PLift (vtest7 692100160 256 4096 precision330 = true) := ⟨by decide +kernel⟩
private theorem block330 : Covers 692100160 694197312 :=
  covers_seven 692100160 256 4096 precision330 (by decide) (by decide) pass330.down

private def precision331 : ℕ := 0x3443233323323244243334334383232233362353353432352433353343352324433233333343333454244434344314335323324422232233242434245235544342354322834322523222353344323334362225232233344423333333454236442332236332124223332253455326323224223243443443532324243432373436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass331 : PLift (vtest7 694197312 256 4096 precision331 = true) := ⟨by decide +kernel⟩
private theorem block331 : Covers 694197312 696294464 :=
  covers_seven 694197312 256 4096 precision331 (by decide) (by decide) pass331.down

private def precision332 : ℕ := 0x2223322232224354524233242332343423443254422223513332323342323224334234331552321424234423528333334334322536222343353331333222333523243634343622222333432433324254344344442343329822243325353332334434321244333343324323422743444753332335243224442323242333332332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass332 : PLift (vtest7 696294464 256 4096 precision332 = true) := ⟨by decide +kernel⟩
private theorem block332 : Covers 696294464 698391616 :=
  covers_seven 696294464 256 4096 precision332 (by decide) (by decide) pass332.down

private def precision333 : ℕ := 0x3445333335234322323433233433344325542333323442342332223323424223434322352222423333333353234244636432322353122422223423432424233324334243644243222533434133344232323231422324323324247252232333234243424252423432123233222444342323232334343335262432342332222243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass333 : PLift (vtest7 698391616 256 4096 precision333 = true) := ⟨by decide +kernel⟩
private theorem block333 : Covers 698391616 700488768 :=
  covers_seven 698391616 256 4096 precision333 (by decide) (by decide) pass333.down

private def precision334 : ℕ := 0x2433423134334344334233323322323343325325236322212633333633222323433332322353231433326312354223333443433324334223332422324334343143332324143442343332232435323432223223223232333242335224233422442363222454222433232322233332232411343342222132344235332222233332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass334 : PLift (vtest7 700488768 256 4096 precision334 = true) := ⟨by decide +kernel⟩
private theorem block334 : Covers 700488768 702585920 :=
  covers_seven 700488768 256 4096 precision334 (by decide) (by decide) pass334.down

private def precision335 : ℕ := 0x2323324623436235134722422333422432333224343243223225435524334344322452222432422435422323214324532334342353234233321233332633432222423342362224323222342333232223242124323322234422232223433233342222342223343233263223335542324432525433633723333333432334322323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass335 : PLift (vtest7 702585920 256 4096 precision335 = true) := ⟨by decide +kernel⟩
private theorem block335 : Covers 702585920 704683072 :=
  covers_seven 702585920 256 4096 precision335 (by decide) (by decide) pass335.down

private def precision336 : ℕ := 0x2333342243355542442253234332223326222442332243324245333333224333326322333323334342425323233234323464443335233335444353232252433333254322342323534422344332352342222334334343222452455323222642233333233323222243323432221323324234322333232446545422235335344443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass336 : PLift (vtest7 704683072 256 4096 precision336 = true) := ⟨by decide +kernel⟩
private theorem block336 : Covers 704683072 706780224 :=
  covers_seven 704683072 256 4096 precision336 (by decide) (by decide) pass336.down

private def precision337 : ℕ := 0x4333322334435434222223262522342328322742225353344333324332342333442331432342233424333332232243312332323242322232344243532233436334143122313633252233435342223233333333243223333225322243324425324332324133532544432251323233532232243353332333333432443444432233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass337 : PLift (vtest7 706780224 256 4096 precision337 = true) := ⟨by decide +kernel⟩
private theorem block337 : Covers 706780224 708877376 :=
  covers_seven 706780224 256 4096 precision337 (by decide) (by decide) pass337.down

private def precision338 : ℕ := 0x4333532333432332242444433224444222344234364325523222324232343234332343343224374323243234435423253323134322333524335133633332326235322534334243222622242374343332223223345334324133323253442343323233233534356222333243522422354333233322322232362213333344233423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass338 : PLift (vtest7 708877376 256 4096 precision338 = true) := ⟨by decide +kernel⟩
private theorem block338 : Covers 708877376 710974528 :=
  covers_seven 708877376 256 4096 precision338 (by decide) (by decide) pass338.down

private def precision339 : ℕ := 0x3132346233344223122342432443334434332326243234344234433352332433242344243233223224423522432424432333333214224422234424254532323334223352244235443233523432344342533443233223326434452223244234333334344223433326232523323525222463242433351233432542332333343253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass339 : PLift (vtest7 710974528 256 4096 precision339 = true) := ⟨by decide +kernel⟩
private theorem block339 : Covers 710974528 713071680 :=
  covers_seven 710974528 256 4096 precision339 (by decide) (by decide) pass339.down

private def precision340 : ℕ := 0x3234532323343321323322224423424423233342225222233432242222542333333223348333232343163542342343434333322222243333436435242422242152333334323431324342362522523432332452323231214423345432334333222252452524323353243232423234434233324433332332242243353423335353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass340 : PLift (vtest7 713071680 256 4096 precision340 = true) := ⟨by decide +kernel⟩
private theorem block340 : Covers 713071680 715168832 :=
  covers_seven 713071680 256 4096 precision340 (by decide) (by decide) pass340.down

private def precision341 : ℕ := 0x3334323222324354523222323233323342133254443222423342123323243333514224243353543733323443223423223322332332354722414542253332643243323422322332224323322242335153463222334443243434423322323354232433963334342432232212544422415235332523433224232414242235543234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass341 : PLift (vtest7 715168832 256 4096 precision341 = true) := ⟨by decide +kernel⟩
private theorem block341 : Covers 715168832 717265984 :=
  covers_seven 715168832 256 4096 precision341 (by decide) (by decide) pass341.down

private def precision342 : ℕ := 0x2223332342222232322433142243334423342332234232436243534343333242322332332333253432334323223422244232344253443532234332425244523132223235212545234335235322143643622323424523233342242722433532433342332434533323352332232242342354534433332134324542422332435536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass342 : PLift (vtest7 717265984 256 4096 precision342 = true) := ⟨by decide +kernel⟩
private theorem block342 : Covers 717265984 719363136 :=
  covers_seven 717265984 256 4096 precision342 (by decide) (by decide) pass342.down

private def precision343 : ℕ := 0x2234326335223233342323543242531263336324424244353232333133633323222223323235364432334433336331235343263224233323443333421332332363423323332534334244323413232544242413233314533331443333324423233423222462431433225434223332233243322334243243354244331235333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass343 : PLift (vtest7 719363136 256 4096 precision343 = true) := ⟨by decide +kernel⟩
private theorem block343 : Covers 719363136 721460288 :=
  covers_seven 719363136 256 4096 precision343 (by decide) (by decide) pass343.down

private def precision344 : ℕ := 0x3334222254352453234433532533333333343421472323322325732261322223334523634423222323422332323223322424334232422222332324233343123353232444223423342212443533233323335232333213232453331253322223334223443243233233434323222533245422333332323524323432533242232232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass344 : PLift (vtest7 721460288 256 4096 precision344 = true) := ⟨by decide +kernel⟩
private theorem block344 : Covers 721460288 723557440 :=
  covers_seven 721460288 256 4096 precision344 (by decide) (by decide) pass344.down

private def precision345 : ℕ := 0x3324523333331234343533133433232534532233322433225233254434233224332442652225333343224133222333434426233424233322444431335323222434242324332222143443225333333353244343233233353533233333343312325323223223244334335332224433324334533234445223435231334322344322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass345 : PLift (vtest7 723557440 256 4096 precision345 = true) := ⟨by decide +kernel⟩
private theorem block345 : Covers 723557440 725654592 :=
  covers_seven 723557440 256 4096 precision345 (by decide) (by decide) pass345.down

private def precision346 : ℕ := 0x3233243442242623323323423443333322426222414145242233222234231244423433232523333135335332327332324435443323324321324355243324423233442263283223233433342343232332224243233332352223233533534337343254263323333533333334233232323322223235243433234343534322332235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass346 : PLift (vtest7 725654592 256 4096 precision346 = true) := ⟨by decide +kernel⟩
private theorem block346 : Covers 725654592 727751744 :=
  covers_seven 725654592 256 4096 precision346 (by decide) (by decide) pass346.down

private def precision347 : ℕ := 0x3344322333322343232235323234733322334323243342354324334821243233223222326433452314346443243545324332253235332424342333366345653241344633322322333223633423342243442332342312233433243235223233242532334423334442212224323223342433342334335424362423336236422432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass347 : PLift (vtest7 727751744 256 4096 precision347 = true) := ⟨by decide +kernel⟩
private theorem block347 : Covers 727751744 729848896 :=
  covers_seven 727751744 256 4096 precision347 (by decide) (by decide) pass347.down

private def precision348 : ℕ := 0x1622232333222244435353323332333533223224333223233362423223262432323542426233122433524335323423232343324332335323322523253432234324446534333323334332222323432223432424544534352242444236423332353422634222233343344332223343223332233333424432233323213333115233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass348 : PLift (vtest7 729848896 256 4096 precision348 = true) := ⟨by decide +kernel⟩
private theorem block348 : Covers 729848896 731946048 :=
  covers_seven 729848896 256 4096 precision348 (by decide) (by decide) pass348.down

private def precision349 : ℕ := 0x2333333233244233323334232324333323534235332333332334337642422242345322342374314323453433423552253313322242533333322242444624334222222343322354313442353232534333222244425324244342323334333422536334431533823125342363322343324424343333233332243322223543413324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass349 : PLift (vtest7 731946048 256 4096 precision349 = true) := ⟨by decide +kernel⟩
private theorem block349 : Covers 731946048 734043200 :=
  covers_seven 731946048 256 4096 precision349 (by decide) (by decide) pass349.down

private def precision350 : ℕ := 0x3324333233323423412222334332432433253423545223224433332224322234256233433343363534434243523233242532232234523332244332354532434364222322231423333333344623234222334232523532226332423322332333343223243233234312324242323232243223353544532242642222644534323241
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass350 : PLift (vtest7 734043200 256 4096 precision350 = true) := ⟨by decide +kernel⟩
private theorem block350 : Covers 734043200 736140352 :=
  covers_seven 734043200 256 4096 precision350 (by decide) (by decide) pass350.down

private def precision351 : ℕ := 0x4333343225334142543432433332422522233332333336334432243253545334333243334532243743432323423432433234242222342253232333324444323433232233232424831223234333323323533543324343243433334231133434233235233423334153542233243235325253332233362132354222323434233523
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass351 : PLift (vtest7 736140352 256 4096 precision351 = true) := ⟨by decide +kernel⟩
private theorem block351 : Covers 736140352 738237504 :=
  covers_seven 736140352 256 4096 precision351 (by decide) (by decide) pass351.down

private def precision352 : ℕ := 0x3333252224223223322433232332132324332344224334425344334432122233433332333323343332234332232232213233234223312343223433332235334442434343443333223332231244226336323337332343432223423233223354233336335712342324534223443434335344414532226132452313544243454334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass352 : PLift (vtest7 738237504 256 4096 precision352 = true) := ⟨by decide +kernel⟩
private theorem block352 : Covers 738237504 740334656 :=
  covers_seven 738237504 256 4096 precision352 (by decide) (by decide) pass352.down

private def precision353 : ℕ := 0x3334433233325243323433225223334234523263425223232453345263212223366233233234222222435333323323232342322322222122232233422443332444323243433335323233222333263242322332326523342274333224236222532274353355244322332322345224223253232322223333273442236444333534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass353 : PLift (vtest7 740334656 256 4096 precision353 = true) := ⟨by decide +kernel⟩
private theorem block353 : Covers 740334656 742431808 :=
  covers_seven 740334656 256 4096 precision353 (by decide) (by decide) pass353.down

private def precision354 : ℕ := 0x2333335432433333442235332234232245354342345421333333263236332352323232333337255322332345323242132332334233333324323223242333344421332532332335172244232333523245232332323423414313423425253433433434312333342225322534333342333225334243242343212332312343333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass354 : PLift (vtest7 742431808 256 4096 precision354 = true) := ⟨by decide +kernel⟩
private theorem block354 : Covers 742431808 744528960 :=
  covers_seven 742431808 256 4096 precision354 (by decide) (by decide) pass354.down

private def precision355 : ℕ := 0x5222346523322244333234353324223253452323353436432234333343432422332244335245333333234334322323534334242332624242234443374233332333333313533335324343442332233322234242233223234332233323354623463222422243443223333243136443343433332233324224333346422135332133
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass355 : PLift (vtest7 744528960 256 4096 precision355 = true) := ⟨by decide +kernel⟩
private theorem block355 : Covers 744528960 746626112 :=
  covers_seven 744528960 256 4096 precision355 (by decide) (by decide) pass355.down

private def precision356 : ℕ := 0x3422323342224323333332223332322332335234323237433544233423442344342254333234443223534223234342343123332222322313222333342334334326534432233322324233432533344242325433232223333224343343332223543335242242215343222222343334444333332323354323344332332443343442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass356 : PLift (vtest7 746626112 256 4096 precision356 = true) := ⟨by decide +kernel⟩
private theorem block356 : Covers 746626112 748723264 :=
  covers_seven 746626112 256 4096 precision356 (by decide) (by decide) pass356.down

private def precision357 : ℕ := 0x24333343423242342332432522322252223313222365a3333344433354333343522263233333333333544242422432525226223335323432423443233324234323544433435332223132322433233333334323433223342433432233354342333524444434334233343133235333552334234433244222433322423253344373
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass357 : PLift (vtest7 748723264 256 4096 precision357 = true) := ⟨by decide +kernel⟩
private theorem block357 : Covers 748723264 750820416 :=
  covers_seven 748723264 256 4096 precision357 (by decide) (by decide) pass357.down

private def precision358 : ℕ := 0x3243353323333233332325222543254222243245432233353321223233442324432443323342332453323523532322633351435423233233322523463344245216632152333433333355543234544342432313423335243134542332432734422335244244334453332225245323323442224242332445484334421344341225
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass358 : PLift (vtest7 750820416 256 4096 precision358 = true) := ⟨by decide +kernel⟩
private theorem block358 : Covers 750820416 752917568 :=
  covers_seven 750820416 256 4096 precision358 (by decide) (by decide) pass358.down

private def precision359 : ℕ := 0x4362223234432335447231252536235423433334333332324324333354252535533233232233323325432332424433433413235435353323332253323233413233532343223353222335234545332444432463332432432225434323223243333334256432324343413343324334232344434334323344335333532442345453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass359 : PLift (vtest7 752917568 256 4096 precision359 = true) := ⟨by decide +kernel⟩
private theorem block359 : Covers 752917568 755014720 :=
  covers_seven 752917568 256 4096 precision359 (by decide) (by decide) pass359.down

private def precision360 : ℕ := 0x4244352221324432332223243234424524534233333226333332334332224233233333353143344333232553223342233233233223245632323453322342423242332232334223342154224453222523322254453236433455353333344342333325353362333354322263223443522322432323323432422243335442323333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass360 : PLift (vtest7 755014720 256 4096 precision360 = true) := ⟨by decide +kernel⟩
private theorem block360 : Covers 755014720 757111872 :=
  covers_seven 755014720 256 4096 precision360 (by decide) (by decide) pass360.down

private def precision361 : ℕ := 0x4344335522324433336452634434234343233312342422332324242344422431422233233461343132232345232222233353246423622233332332522223322353243233332223343342324333435222235423232234323243333325243342435245343333233243243233232553424125323543253374332223243532223254
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass361 : PLift (vtest7 757111872 256 4096 precision361 = true) := ⟨by decide +kernel⟩
private theorem block361 : Covers 757111872 759209024 :=
  covers_seven 757111872 256 4096 precision361 (by decide) (by decide) pass361.down

private def precision362 : ℕ := 0x3252323333364344235335223223333233336126224242464822424323423542433233422422323352233632223351354324332222221344633334135223223321223323534225325333435233243433325522425323334244433353423234223343333225322534443534333232343756453322333434433222242326322323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass362 : PLift (vtest7 759209024 256 4096 precision362 = true) := ⟨by decide +kernel⟩
private theorem block362 : Covers 759209024 761306176 :=
  covers_seven 759209024 256 4096 precision362 (by decide) (by decide) pass362.down

private def precision363 : ℕ := 0x5462332432334123432324443222324332232434422444324323263133334354274235331342433322222333633523534343444144322231463321334343233553224534263331524232234242323453434453234343432235325344465434442233434343232443453423444423245434332224244123332342432432333421
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass363 : PLift (vtest7 761306176 256 4096 precision363 = true) := ⟨by decide +kernel⟩
private theorem block363 : Covers 761306176 763403328 :=
  covers_seven 761306176 256 4096 precision363 (by decide) (by decide) pass363.down

private def precision364 : ℕ := 0x4344343334423343332533433242334323222522234231443444332333433444523214345333433324342432424352334243313322224332242362213322223275343352324225322323832533322322343322524233235425432332332252423322232323233333332332343232331532234233233523433123253452552133
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass364 : PLift (vtest7 763403328 256 4096 precision364 = true) := ⟨by decide +kernel⟩
private theorem block364 : Covers 763403328 765500480 :=
  covers_seven 763403328 256 4096 precision364 (by decide) (by decide) pass364.down

private def precision365 : ℕ := 0x2322332445222161242432343242433423233336433423353343333322273332222312433431223124243233342733232226332333622123233231242353533253332122343332232233434422432353343432332144344234322352232244332342355332232432333364543343343532322332433436324462335244223433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass365 : PLift (vtest7 765500480 256 4096 precision365 = true) := ⟨by decide +kernel⟩
private theorem block365 : Covers 765500480 767597632 :=
  covers_seven 765500480 256 4096 precision365 (by decide) (by decide) pass365.down

private def precision366 : ℕ := 0x3333432433734424322443336452433242422344234244233332232263324223234344333242443223233334323423433323323333212332231345445331232345234232415222242242333314243333222335443542222323422223422422423143322123235336224232433435353233242322444423222342342323323223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass366 : PLift (vtest7 767597632 256 4096 precision366 = true) := ⟨by decide +kernel⟩
private theorem block366 : Covers 767597632 769694784 :=
  covers_seven 767597632 256 4096 precision366 (by decide) (by decide) pass366.down

private def precision367 : ℕ := 0x2467434453224432233333334324223333322333443235231335222653332333342232223342453433222322233333331352342233634423255633332332532333334333333232124333332233332335346453342323233212633243332225331343322333443432322543432344243233225222234137433343232312442533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass367 : PLift (vtest7 769694784 256 4096 precision367 = true) := ⟨by decide +kernel⟩
private theorem block367 : Covers 769694784 771791936 :=
  covers_seven 769694784 256 4096 precision367 (by decide) (by decide) pass367.down

private def precision368 : ℕ := 0x3333533344232234722233432533524443352333542244236353422442533324333323322333433324224433325443324232233423222336224352423242532322223323322343324242343225334332544243333263533232233223434535333433334323243442425442443262322244242443324223222222333246224233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass368 : PLift (vtest7 771791936 256 4096 precision368 = true) := ⟨by decide +kernel⟩
private theorem block368 : Covers 771791936 773889088 :=
  covers_seven 771791936 256 4096 precision368 (by decide) (by decide) pass368.down

private def precision369 : ℕ := 0x3326432343323322423542533333233443433335242333433322222344353332333333233244454424232333234334263325733342433422344333223232223233343233273232223234233232534233234425243533272343433753333233243423323423433352434233443344433333223423122233322243443323332433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass369 : PLift (vtest7 773889088 256 4096 precision369 = true) := ⟨by decide +kernel⟩
private theorem block369 : Covers 773889088 775986240 :=
  covers_seven 773889088 256 4096 precision369 (by decide) (by decide) pass369.down

private def precision370 : ℕ := 0x2362222242433324452333433222324343333322323742335228433242322322233132463252632323323324432224323232334222222233233332373432334233423322255232243435323722424122523242222221423553335632522343322313324244433432532223433422532522234333324433633351443223343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass370 : PLift (vtest7 775986240 256 4096 precision370 = true) := ⟨by decide +kernel⟩
private theorem block370 : Covers 775986240 778083392 :=
  covers_seven 775986240 256 4096 precision370 (by decide) (by decide) pass370.down

private def precision371 : ℕ := 0x6223235342435523333312555143223342443443674434232243422222351532233632353223532252443444522343252333345232343434422533232434333323413242234132433323332223264332224333354242224344423123323366231334325433632422322332334422534453223333242464351232422333324133
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass371 : PLift (vtest7 778083392 256 4096 precision371 = true) := ⟨by decide +kernel⟩
private theorem block371 : Covers 778083392 780180544 :=
  covers_seven 778083392 256 4096 precision371 (by decide) (by decide) pass371.down

private def precision372 : ℕ := 0x5241224324234232333731224343224334223244443222232223254244333463243322322225553233322233234344422232442213233323323224243233454352433242623333242444243334252222344452243323342323312443333233422244343343246755342342222224324222235325224333343224423213333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass372 : PLift (vtest7 780180544 256 4096 precision372 = true) := ⟨by decide +kernel⟩
private theorem block372 : Covers 780180544 782277696 :=
  covers_seven 780180544 256 4096 precision372 (by decide) (by decide) pass372.down

private def precision373 : ℕ := 0x3323233221323434337724444233333653333435436333323323334253544323244142642442222333523235222342333323443422433233421333242543223232333252327333253334234244423432235443343443222544143333234333442324343423143322522434223432322333453324535442342341343262132332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass373 : PLift (vtest7 782277696 256 4096 precision373 = true) := ⟨by decide +kernel⟩
private theorem block373 : Covers 782277696 784374848 :=
  covers_seven 782277696 256 4096 precision373 (by decide) (by decide) pass373.down

private def precision374 : ℕ := 0x243134223436433423353633324432332344223322242242343433332443345243334334423343323135263254462243432a423234314434432325424453312445442332345333461325444223332133335324232233342224432222232352332234314342333342233325323232243444422234222525451323322243423232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass374 : PLift (vtest7 784374848 256 4096 precision374 = true) := ⟨by decide +kernel⟩
private theorem block374 : Covers 784374848 786472000 :=
  covers_seven 784374848 256 4096 precision374 (by decide) (by decide) pass374.down

private def precision375 : ℕ := 0x2233243333323433334233322522433243321323232334224232442353323423142536537523544232225224331222334422333324242345233423223424222423452362243332432344332243432622233232643322332233232442321242323223533333122333432232253445232333422322334222423222232231323433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass375 : PLift (vtest7 786472000 256 4096 precision375 = true) := ⟨by decide +kernel⟩
private theorem block375 : Covers 786472000 788569152 :=
  covers_seven 786472000 256 4096 precision375 (by decide) (by decide) pass375.down

private def precision376 : ℕ := 0x3233253334334344124333233222233533332342232323223342324333333422222552323253345433222223333323323323352344365543433334333455254222324225344233443333334442222442242322442352333615244436232332233233433323153344322334333344224333233533342323644232737232334443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass376 : PLift (vtest7 788569152 256 4096 precision376 = true) := ⟨by decide +kernel⟩
private theorem block376 : Covers 788569152 790666304 :=
  covers_seven 788569152 256 4096 precision376 (by decide) (by decide) pass376.down

private def precision377 : ℕ := 0x3214433442433332333445433234322232334336444332244332724442653234224443333343333234534434234243423225335232323243362432435234224242332422332323224324322424332433232234224433225433423333243325421442236234434312463333232415333944222233345222222462422372342232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass377 : PLift (vtest7 790666304 256 4096 precision377 = true) := ⟨by decide +kernel⟩
private theorem block377 : Covers 790666304 792763456 :=
  covers_seven 790666304 256 4096 precision377 (by decide) (by decide) pass377.down

private def precision378 : ℕ := 0x3343343323224453252434431323346422322323333423222343333242333432225232236543322332343223253243333442225334423334222252332333542313623324434342344222333332224243433322343334433234446233233323332323333423334332353223443421244333321235233333233324333422233224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass378 : PLift (vtest7 792763456 256 4096 precision378 = true) := ⟨by decide +kernel⟩
private theorem block378 : Covers 792763456 794860608 :=
  covers_seven 792763456 256 4096 precision378 (by decide) (by decide) pass378.down

private def precision379 : ℕ := 0x4243523424354423334433532344334533534354323332643143532532232445422234333344533234634354323342642313445223332243333332233234322343455422432231321333424334539442325236234534422361352243243224452242222232322334225425643222463233233743334253342332233332337234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass379 : PLift (vtest7 794860608 256 4096 precision379 = true) := ⟨by decide +kernel⟩
private theorem block379 : Covers 794860608 796957760 :=
  covers_seven 794860608 256 4096 precision379 (by decide) (by decide) pass379.down

private def precision380 : ℕ := 0x4323353333422327222323235332422335532242452233342333332352352324432233343132243332223534363132232342343333422232324235424322323423244545433722243223232242332243232244423235324433223343423432333444444442333434213333222353263223223344232323533248234353222422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass380 : PLift (vtest7 796957760 256 4096 precision380 = true) := ⟨by decide +kernel⟩
private theorem block380 : Covers 796957760 799054912 :=
  covers_seven 796957760 256 4096 precision380 (by decide) (by decide) pass380.down

private def precision381 : ℕ := 0x2342442523233323343422633232233322332334223534243436233333244336334212252532342433231334323323131333333322443514233233243223323332333533224242334233325352252232425214442433223246233423535324334644342324322324222323444643323553442432342332623323433231234532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass381 : PLift (vtest7 799054912 256 4096 precision381 = true) := ⟨by decide +kernel⟩
private theorem block381 : Covers 799054912 801152064 :=
  covers_seven 799054912 256 4096 precision381 (by decide) (by decide) pass381.down

private def precision382 : ℕ := 0x3223322364423343343351243335231233334353222233432353532434224431344263334322333443322442132334232252243433532454326223342236422444343543333235431342343333242353343243353334343462345123244432335223435223232223324543326433254333235232325423224325212224322353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass382 : PLift (vtest7 801152064 256 4096 precision382 = true) := ⟨by decide +kernel⟩
private theorem block382 : Covers 801152064 803249216 :=
  covers_seven 801152064 256 4096 precision382 (by decide) (by decide) pass382.down

private def precision383 : ℕ := 0x4325231234a24233122252222232333322332322332234333231342223562352323363425321234223233223344422423322362322233321333234433524234252225234632235412446243422223224543333342336533452433223233323223343233242233233334244223423234324434253436242324422412453222232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass383 : PLift (vtest7 803249216 256 4096 precision383 = true) := ⟨by decide +kernel⟩
private theorem block383 : Covers 803249216 805346368 :=
  covers_seven 803249216 256 4096 precision383 (by decide) (by decide) pass383.down

private def precision384 : ℕ := 0x3244434253322232433434444542232343322352235252235333323322234334232233442335242522424334424352224333423233212334334323332225252341453223323433532443433224333442223234432232332423323332443233232224223422235334534332243242332433322223362343233333445342234233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass384 : PLift (vtest7 805346368 256 4096 precision384 = true) := ⟨by decide +kernel⟩
private theorem block384 : Covers 805346368 807443520 :=
  covers_seven 805346368 256 4096 precision384 (by decide) (by decide) pass384.down

private def precision385 : ℕ := 0x2333233343222452254344453434343211563323242432223234332333235222245622222332334232244553233326343232323423253714353524463442333243333442433232532353223335234335442222433334334345223234324443234231343323423323244232233423343244338333232424443442242333233333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass385 : PLift (vtest7 807443520 256 4096 precision385 = true) := ⟨by decide +kernel⟩
private theorem block385 : Covers 807443520 809540672 :=
  covers_seven 807443520 256 4096 precision385 (by decide) (by decide) pass385.down

private def precision386 : ℕ := 0x2322335334422323223236433432443333324323434254722335342242232332343474343252435232424244222324253235324323253263333335335343322324533128326232435334223336328223242232423353343344333732523243234463222222333123222343423333323233423346224243433223324242243333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass386 : PLift (vtest7 809540672 256 4096 precision386 = true) := ⟨by decide +kernel⟩
private theorem block386 : Covers 809540672 811637824 :=
  covers_seven 809540672 256 4096 precision386 (by decide) (by decide) pass386.down

private def precision387 : ℕ := 0x2412322324543332333443433234232423352223443332353441323235322344433224222433222233145422335322332234323222443322233445323334222223323444223732233523222442523223223533222423343222223333232222314244223424232352335333523323343342763332422543541434235323233333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass387 : PLift (vtest7 811637824 256 4096 precision387 = true) := ⟨by decide +kernel⟩
private theorem block387 : Covers 811637824 813734976 :=
  covers_seven 811637824 256 4096 precision387 (by decide) (by decide) pass387.down

private def precision388 : ℕ := 0x3442424315234233253226243233433334233425242424244233423123334223423322344243443334215234333333322434224222224222413332335423423246454522324333263352466253323322343222434343324634254423222323342234324233633233254533223422423222342232224543433345243223233324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass388 : PLift (vtest7 813734976 256 4096 precision388 = true) := ⟨by decide +kernel⟩
private theorem block388 : Covers 813734976 815832128 :=
  covers_seven 813734976 256 4096 precision388 (by decide) (by decide) pass388.down

private def precision389 : ℕ := 0x5223323335622323334222244434432632332243332422533452323314424532234333323244532233343242233243333243323353421434424353262332553224142224322343213243332432353452324433384332343344324243343223542324333322325422242232242523233333244426332233532232223322343232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass389 : PLift (vtest7 815832128 256 4096 precision389 = true) := ⟨by decide +kernel⟩
private theorem block389 : Covers 815832128 817929280 :=
  covers_seven 815832128 256 4096 precision389 (by decide) (by decide) pass389.down

private def precision390 : ℕ := 0x3275532234612333433332333332232333424224233322342222222433323323353435333232433233234232633533331234232344233434233352443234222455363241223332332433453443423232232323453543542344233323322332322524344323322442342334333322343422332143332333332221313222344332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass390 : PLift (vtest7 817929280 256 4096 precision390 = true) := ⟨by decide +kernel⟩
private theorem block390 : Covers 817929280 820026432 :=
  covers_seven 817929280 256 4096 precision390 (by decide) (by decide) pass390.down

private def precision391 : ℕ := 0x4333334243213342435226842424325323353254222333223534342323331242233522232243422352442333552225423323342333443434224224252323333253313332432432422632443233234344324323243226334251342543242224435222562336242354333422324243333443223333224624433242421234343233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass391 : PLift (vtest7 820026432 256 4096 precision391 = true) := ⟨by decide +kernel⟩
private theorem block391 : Covers 820026432 822123584 :=
  covers_seven 820026432 256 4096 precision391 (by decide) (by decide) pass391.down

private def precision392 : ℕ := 0x5324434222244223332423431332724336323334222122225333334232222433432222142431333332234424323334222323232443243425355324452442322322443233424333533523223334323332234332234453332323334333443423324542423333234433323442324342332345323233342332332324323244323243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass392 : PLift (vtest7 822123584 256 4096 precision392 = true) := ⟨by decide +kernel⟩
private theorem block392 : Covers 822123584 824220736 :=
  covers_seven 822123584 256 4096 precision392 (by decide) (by decide) pass392.down

private def precision393 : ℕ := 0x4434243442534222334253423334245442432212442233322452232235843233434133312433442333232443432322223642233242322133432432422221323222324332433262333224222332241332332333123323334333222244242333334332336332333333423333322334212334232425343432323522335333243333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass393 : PLift (vtest7 824220736 256 4096 precision393 = true) := ⟨by decide +kernel⟩
private theorem block393 : Covers 824220736 826317888 :=
  covers_seven 824220736 256 4096 precision393 (by decide) (by decide) pass393.down

private def precision394 : ℕ := 0x9433432522643423362263346333235324323343343332242342224343333342334345534442343313234243224342223231333333438432234322332253332333322323476333352323263243424353333434243331232433322142233333243373333333244333123264342233335446422255322433844432423253332352
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass394 : PLift (vtest7 826317888 256 4096 precision394 = true) := ⟨by decide +kernel⟩
private theorem block394 : Covers 826317888 828415040 :=
  covers_seven 826317888 256 4096 precision394 (by decide) (by decide) pass394.down

private def precision395 : ℕ := 0x1244242333325323332332243324732323252422343523222223423322233324531236332333233343333332533343323342232531254222233443235234443541324333322444462324334423343434232234332343344442534334322223444432242542243325232323435324322312222331333221223333332463333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass395 : PLift (vtest7 828415040 256 4096 precision395 = true) := ⟨by decide +kernel⟩
private theorem block395 : Covers 828415040 830512192 :=
  covers_seven 828415040 256 4096 precision395 (by decide) (by decide) pass395.down

private def precision396 : ℕ := 0x2322333244223323333434324433533224243422332222243338526523433444732432333333521232443333422223235533332423433522232432344243224353323443343323523342323453421353443342343233345235434533422442423234542233433223323324642322321233354333432333543433342524224232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass396 : PLift (vtest7 830512192 256 4096 precision396 = true) := ⟨by decide +kernel⟩
private theorem block396 : Covers 830512192 832609344 :=
  covers_seven 830512192 256 4096 precision396 (by decide) (by decide) pass396.down

private def precision397 : ℕ := 0x5334223322412322333553523332442232344233243333223132623344422323342333543223342321233633323223244443452442354344435263233323232222424342353253232523234243332344313333233332334232324333124536433332235344333332363432442434423323333533423345324233433233334233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass397 : PLift (vtest7 832609344 256 4096 precision397 = true) := ⟨by decide +kernel⟩
private theorem block397 : Covers 832609344 834706496 :=
  covers_seven 832609344 256 4096 precision397 (by decide) (by decide) pass397.down

private def precision398 : ℕ := 0x4353433225234234212233242231342223642234332343434222324232224354433324242334322322327342342236342363334434224342212832322223333232245232334333323332423233333323421333234532533243236633322324322432324253533423234622335323335422564532344342335235342242232423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass398 : PLift (vtest7 834706496 256 4096 precision398 = true) := ⟨by decide +kernel⟩
private theorem block398 : Covers 834706496 836803648 :=
  covers_seven 834706496 256 4096 precision398 (by decide) (by decide) pass398.down

private def precision399 : ℕ := 0x1363343343332324242234322432332323225323435225422442324334422342323333424333633224324335333232321422422324422332332422323322332332332233433443442322425342335234263334333543323322264323323343323442343224433223342332365334432234435336382223532442632322332332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass399 : PLift (vtest7 836803648 256 4096 precision399 = true) := ⟨by decide +kernel⟩
private theorem block399 : Covers 836803648 838900800 :=
  covers_seven 836803648 256 4096 precision399 (by decide) (by decide) pass399.down

private def precision400 : ℕ := 0x2224244722134435433432324232393455333343643444342224335523422244645345332363232212333454452233344342644233533244133324333432435332732332434332432323433456233223222332442343223235323225422235323334222325323324423323452244232222222343345323324324353332322344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass400 : PLift (vtest7 838900800 256 4096 precision400 = true) := ⟨by decide +kernel⟩
private theorem block400 : Covers 838900800 840997952 :=
  covers_seven 838900800 256 4096 precision400 (by decide) (by decide) pass400.down

private def precision401 : ℕ := 0x5332433433332334254351426254322333334123433432334433233333234333325245423342322232543422225324233353226543323332452464341324332332323433224241342523445324343323223133223334332232423222433332243434234333234423233253245515133334422441353332344222342435323243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass401 : PLift (vtest7 840997952 256 4096 precision401 = true) := ⟨by decide +kernel⟩
private theorem block401 : Covers 840997952 843095104 :=
  covers_seven 840997952 256 4096 precision401 (by decide) (by decide) pass401.down

private def precision402 : ℕ := 0x3332423522342233434222432322422334434325333432632335263323334353424322334333233332245644433243314322633423334232332343322322222333533233722342344331232433432281343453143242253233532333324333232233234343332233333432374453334223233332242344363235222324333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass402 : PLift (vtest7 843095104 256 4096 precision402 = true) := ⟨by decide +kernel⟩
private theorem block402 : Covers 843095104 845192256 :=
  covers_seven 843095104 256 4096 precision402 (by decide) (by decide) pass402.down

private def precision403 : ℕ := 0x2223433623223332333332233332242433323222263342262242343532333433245332433322223433223255332222444352243543222344255433333333223423353353343343322332433345232333432432244243533133334232253324332224442351342334442553234314424542332432223424344263321343344442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass403 : PLift (vtest7 845192256 256 4096 precision403 = true) := ⟨by decide +kernel⟩
private theorem block403 : Covers 845192256 847289408 :=
  covers_seven 845192256 256 4096 precision403 (by decide) (by decide) pass403.down

private def precision404 : ℕ := 0x4221432223324433323225241233323237133333432333433132232432452323343323323444224412324333432224352434334332413342322355342333332644234322332413333223342334333234332434233273323242323332332344323331213233222434235323233323342314523353332423422232322332752333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass404 : PLift (vtest7 847289408 256 4096 precision404 = true) := ⟨by decide +kernel⟩
private theorem block404 : Covers 847289408 849386560 :=
  covers_seven 847289408 256 4096 precision404 (by decide) (by decide) pass404.down

private def precision405 : ℕ := 0x2322322242321333342333243424332336323333633233227422533252123243335323245323232333243422233232462323223522235233223333233233434224342222243454233322363333335236322337235332223332432342445523434442222423343333533244235432242322423632243333322323233333342322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass405 : PLift (vtest7 849386560 256 4096 precision405 = true) := ⟨by decide +kernel⟩
private theorem block405 : Covers 849386560 851483712 :=
  covers_seven 849386560 256 4096 precision405 (by decide) (by decide) pass405.down

private def precision406 : ℕ := 0x4245242332234332233232333333434232334223324512252322333422342544432742432223233324232322432223332335343232434412242326433333452324232573331342523342432422424433323222423222333233324253243123544432444352342333335313333342233222243332434353524332323212225243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass406 : PLift (vtest7 851483712 256 4096 precision406 = true) := ⟨by decide +kernel⟩
private theorem block406 : Covers 851483712 853580864 :=
  covers_seven 851483712 256 4096 precision406 (by decide) (by decide) pass406.down

private def precision407 : ℕ := 0x4743347433233132424325433242524343745332222422333355243425223225332523231332642362623343423242342333324343223334333222532333243322253343334333334332544222425332333362423234325242223324325234343233333233322324223333343233323335642434643242222622332323322484
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass407 : PLift (vtest7 853580864 256 4096 precision407 = true) := ⟨by decide +kernel⟩
private theorem block407 : Covers 853580864 855678016 :=
  covers_seven 853580864 256 4096 precision407 (by decide) (by decide) pass407.down

private def precision408 : ℕ := 0x2321662132424233233434224325634222142633123345434332344233324244444322433322323433233242444234335333345253462345453524233233523532363723425222432322253322224424423623233422343433352123443224324323653223332324324332334322245326333432432432243342532534354253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass408 : PLift (vtest7 855678016 256 4096 precision408 = true) := ⟨by decide +kernel⟩
private theorem block408 : Covers 855678016 857775168 :=
  covers_seven 855678016 256 4096 precision408 (by decide) (by decide) pass408.down

private def precision409 : ℕ := 0x3326325344323324432231233524433324334342332232253223222314233334333323233262532123233322223352232333242542223337233224221243233422223454333442226453422232432332732423443334242323232234222353243253243343333425334351543452253323361233423242353362332522423233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass409 : PLift (vtest7 857775168 256 4096 precision409 = true) := ⟨by decide +kernel⟩
private theorem block409 : Covers 857775168 859872320 :=
  covers_seven 857775168 256 4096 precision409 (by decide) (by decide) pass409.down

private def precision410 : ℕ := 0x2213334223424435534564352233343532332452332222344212324333332223222233435234536332253335343334422322333233232445113432234334545223224422524333422333235427342423334223333432351344423232232422443443325333353442223423333332432232333365323435323333322333525233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass410 : PLift (vtest7 859872320 256 4096 precision410 = true) := ⟨by decide +kernel⟩
private theorem block410 : Covers 859872320 861969472 :=
  covers_seven 859872320 256 4096 precision410 (by decide) (by decide) pass410.down

private def precision411 : ℕ := 0x3342243433232324544222232347324322344322233343233223324444247233232333333233434422252443212425343333322233242422442343332333343351453443237435432255333525463321443333446433252331235343332442254224313343432233432244342133536324332223523533533324334452432224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass411 : PLift (vtest7 861969472 256 4096 precision411 = true) := ⟨by decide +kernel⟩
private theorem block411 : Covers 861969472 864066624 :=
  covers_seven 861969472 256 4096 precision411 (by decide) (by decide) pass411.down

private def precision412 : ℕ := 0x3344232362234343232334434232533323122343323232332324222252433434312222453342223433335233322232322234322424333453332324333233533432353343334155332333224414323332324342332324335432722423352634223323543353133323352323332234222223132334223344522422242324442234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass412 : PLift (vtest7 864066624 256 4096 precision412 = true) := ⟨by decide +kernel⟩
private theorem block412 : Covers 864066624 866163776 :=
  covers_seven 864066624 256 4096 precision412 (by decide) (by decide) pass412.down

private def precision413 : ℕ := 0x2322333432323242342444431535322332643343542234343342322234322233342434242553533442233234333343442334432323333432444123524233322233333132322423522523523433332333122224223233223334444612423432443223323233334423233233323333323364433222344313344343432332331334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass413 : PLift (vtest7 866163776 256 4096 precision413 = true) := ⟨by decide +kernel⟩
private theorem block413 : Covers 866163776 868260928 :=
  covers_seven 866163776 256 4096 precision413 (by decide) (by decide) pass413.down

private def precision414 : ℕ := 0x3534525132443353242223423223434243333234424334523222224333322333632243422333257223323444224435413433233222325313331226253222223234473253332222533233324357313533322334332432433432234332223333222322313233332325223445334333332343253333533432543123223443332433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass414 : PLift (vtest7 868260928 256 4096 precision414 = true) := ⟨by decide +kernel⟩
private theorem block414 : Covers 868260928 870358080 :=
  covers_seven 868260928 256 4096 precision414 (by decide) (by decide) pass414.down

private def precision415 : ℕ := 0x3233244223535323532344532322322225363423332372333743432343233343333321225331242524335335321233462425452333233232336427232344224333223222223223532322232254524433322433324523322342333345243333432433343365215243322223443423433333223342343344231246234333342314
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass415 : PLift (vtest7 870358080 256 4096 precision415 = true) := ⟨by decide +kernel⟩
private theorem block415 : Covers 870358080 872455232 :=
  covers_seven 870358080 256 4096 precision415 (by decide) (by decide) pass415.down

private def precision416 : ℕ := 0x3422322243422322433622353334424443522643334334223443262433532323224533243323321432323553344323462544233423323241224463333332325454232243533334432333423522433232244332243223333432332243222432433623322323222333243324423431543242333332352332233224234435232323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass416 : PLift (vtest7 872455232 256 4096 precision416 = true) := ⟨by decide +kernel⟩
private theorem block416 : Covers 872455232 874552384 :=
  covers_seven 872455232 256 4096 precision416 (by decide) (by decide) pass416.down

private def precision417 : ℕ := 0x3244432533132323222343323323134223332333322233333533342233325632342433523434221242433323442322433223323222316322424242435326232224322442233332322432334223333214323232224334232335324233333334435222526234263435332243352323333543332246232222264333332243443252
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass417 : PLift (vtest7 874552384 256 4096 precision417 = true) := ⟨by decide +kernel⟩
private theorem block417 : Covers 874552384 876649536 :=
  covers_seven 874552384 256 4096 precision417 (by decide) (by decide) pass417.down

private def precision418 : ℕ := 0x3424233324433434233323313222322333222363333462424334444333232243342622652434333432541435332344452234433334341324231324222233222233332323222333343224333432432322622462235343325223322223223433623433433243132433346434242163314433353233223232442242333352433323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass418 : PLift (vtest7 876649536 256 4096 precision418 = true) := ⟨by decide +kernel⟩
private theorem block418 : Covers 876649536 878746688 :=
  covers_seven 876649536 256 4096 precision418 (by decide) (by decide) pass418.down

private def precision419 : ℕ := 0x4333322242255632453425328234233233332333333434223332533432323414512324222243353342332443222353342435224232242235325333322424222423243233334422322235273232232322244533333534323313332242422254232234232324333333322233324334334344322444244323332334255222442426
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass419 : PLift (vtest7 878746688 256 4096 precision419 = true) := ⟨by decide +kernel⟩
private theorem block419 : Covers 878746688 880843840 :=
  covers_seven 878746688 256 4096 precision419 (by decide) (by decide) pass419.down

private def precision420 : ℕ := 0x2634244323322237323243343234225234233333223322233223334441322233622333353344423223224342332352323153433354532422344333222513423332253353544442233353332326333336334363332522222433233333335335323222233331333234623342324543322334233424422133346232234324244223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass420 : PLift (vtest7 880843840 256 4096 precision420 = true) := ⟨by decide +kernel⟩
private theorem block420 : Covers 880843840 882940992 :=
  covers_seven 880843840 256 4096 precision420 (by decide) (by decide) pass420.down

private def precision421 : ℕ := 0x3242422334273343123342433222443423242212334322221252442332442633233223544333223324334534235323231533435435444243313354332343436433222322524236333332323344343343314234346422552442333336342533244243333323334243332333233222242243343332423322222323223262331344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass421 : PLift (vtest7 882940992 256 4096 precision421 = true) := ⟨by decide +kernel⟩
private theorem block421 : Covers 882940992 885038144 :=
  covers_seven 882940992 256 4096 precision421 (by decide) (by decide) pass421.down

private def precision422 : ℕ := 0x4243443233432231354333242354334334334424363422243333232334243333334423534323122233332323442353422433233244333343433455222335443324325224244353334333235323337332323423336244323425343333243352242342343234234224332233234333332426446235323233332232234234132434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass422 : PLift (vtest7 885038144 256 4096 precision422 = true) := ⟨by decide +kernel⟩
private theorem block422 : Covers 885038144 887135296 :=
  covers_seven 885038144 256 4096 precision422 (by decide) (by decide) pass422.down

private def precision423 : ℕ := 0x2332322524232244233224332523324243445432233132372332252242433324233345225342323333264223325352432645743343452322423124514322224222432433433224333333323433532632242232435234535332343234332143352522224422333243222335213243233323544336441532462352332454224223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass423 : PLift (vtest7 887135296 256 4096 precision423 = true) := ⟨by decide +kernel⟩
private theorem block423 : Covers 887135296 889232448 :=
  covers_seven 887135296 256 4096 precision423 (by decide) (by decide) pass423.down

private def precision424 : ℕ := 0x2312442432453243433222232232424333224333222422232343224253324532442432322333444336243364623433333323412244322223323442333422634226243324322322243333344253323224232344233332463334233233333333344533323243223342333733424232353223333223322333336233533333523444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass424 : PLift (vtest7 889232448 256 4096 precision424 = true) := ⟨by decide +kernel⟩
private theorem block424 : Covers 889232448 891329600 :=
  covers_seven 889232448 256 4096 precision424 (by decide) (by decide) pass424.down

private def precision425 : ℕ := 0x32232235823323442322323342223332236342434433443422434322434343634132233434242326342333243323332345422b3632562333631333234232333326345342334232245254334432334423333422433222323422454335334433222233223233244234443233432444332344532325432232333432354434323333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass425 : PLift (vtest7 891329600 256 4096 precision425 = true) := ⟨by decide +kernel⟩
private theorem block425 : Covers 891329600 893426752 :=
  covers_seven 891329600 256 4096 precision425 (by decide) (by decide) pass425.down

private def precision426 : ℕ := 0x2442223444243241236243434333523223433323233323342223542333434133322223544345344232262443434323222342254243522234533313344532334434444134224223223424342443232333333223432428332333422343334245423233433425332442233343233343132343233242223224234433233134222423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass426 : PLift (vtest7 893426752 256 4096 precision426 = true) := ⟨by decide +kernel⟩
private theorem block426 : Covers 893426752 895523904 :=
  covers_seven 893426752 256 4096 precision426 (by decide) (by decide) pass426.down

private def precision427 : ℕ := 0x3432235223544613436222231432213232323243556323523342553222434231473533233333433642252433236332334224343342356322524225422323323225333431242334324363243231213443333333334225444222242454224262441333236233332213345423222245332321243333243242343333242232343342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass427 : PLift (vtest7 895523904 256 4096 precision427 = true) := ⟨by decide +kernel⟩
private theorem block427 : Covers 895523904 897621056 :=
  covers_seven 895523904 256 4096 precision427 (by decide) (by decide) pass427.down

private def precision428 : ℕ := 0x4423244443333453322342434234213423422244334533423222323332323233132423334345223325553432233323644433422324331233433433243434534323334563222222224273265224342453334233332634242234333422542353343333233223233442633227332314334544445323323223532322223284424333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass428 : PLift (vtest7 897621056 256 4096 precision428 = true) := ⟨by decide +kernel⟩
private theorem block428 : Covers 897621056 899718208 :=
  covers_seven 897621056 256 4096 precision428 (by decide) (by decide) pass428.down

private def precision429 : ℕ := 0x2342535332343455222333543233352123323521363323342523323243634345332443333334532232362343323325223333325334332233434932333225423232423432226436242221233323433733532532262423421425423333322332223224221232324232422321233322323534443334223222446613333433234243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass429 : PLift (vtest7 899718208 256 4096 precision429 = true) := ⟨by decide +kernel⟩
private theorem block429 : Covers 899718208 901815360 :=
  covers_seven 899718208 256 4096 precision429 (by decide) (by decide) pass429.down

private def precision430 : ℕ := 0x3422243433324533353223222224424443336323223222444333343414243334232323332433347123543223323344432532332543332523334424434334332242322242324233322332223333322433328334233345333424424233244423322362524323333235333422322224232323433323242222223323435433423424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass430 : PLift (vtest7 901815360 256 4096 precision430 = true) := ⟨by decide +kernel⟩
private theorem block430 : Covers 901815360 903912512 :=
  covers_seven 901815360 256 4096 precision430 (by decide) (by decide) pass430.down

private def precision431 : ℕ := 0x2422323344143233423233232336312226524323233354222342533333222132243444344234223232334524332345323633253243232323332232523423342234213231342323235213444343334433233343235453532342453233434332342345232432252543433222423333223235322222433332233352333382543343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass431 : PLift (vtest7 903912512 256 4096 precision431 = true) := ⟨by decide +kernel⟩
private theorem block431 : Covers 903912512 906009664 :=
  covers_seven 903912512 256 4096 precision431 (by decide) (by decide) pass431.down

private def precision432 : ℕ := 0x2334232424344433462342346242424344233343234324344334536556254223223522241343343223333224222275242422222434535232433343327453253622524234333333222253222422423332363553624443242344232434225222344433623423333332363222224424225335223443323524223442324433332324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass432 : PLift (vtest7 906009664 256 4096 precision432 = true) := ⟨by decide +kernel⟩
private theorem block432 : Covers 906009664 908106816 :=
  covers_seven 906009664 256 4096 precision432 (by decide) (by decide) pass432.down

private def precision433 : ℕ := 0x2243423322333243541232333623234223623334424343343233424354233443331242353431224332231232223233423331335322444233422233322343433422333344242233224353533423245235232242333443324333332524332442422243333252424442324424324335423222222423332222223243342244232442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass433 : PLift (vtest7 908106816 256 4096 precision433 = true) := ⟨by decide +kernel⟩
private theorem block433 : Covers 908106816 910203968 :=
  covers_seven 908106816 256 4096 precision433 (by decide) (by decide) pass433.down

private def precision434 : ℕ := 0x344233233a922335234314342321342223432333132533423323213332333233328343333333333323254322442363633232243243233224322327321323242343623342334324333424336432613323324524224233253322333326332222422433542343436425553353322333542423312432344322232242334236333633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass434 : PLift (vtest7 910203968 256 4096 precision434 = true) := ⟨by decide +kernel⟩
private theorem block434 : Covers 910203968 912301120 :=
  covers_seven 910203968 256 4096 precision434 (by decide) (by decide) pass434.down

private def precision435 : ℕ := 0x2433423223324823433252322325233323253233365324433222252232375242335233322435542232322252254523332433232533533444314323343223233323222524622334333343333452364333233222434253232434333233235533434232261242333325332233323342344224333334444233263232224332224324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass435 : PLift (vtest7 912301120 256 4096 precision435 = true) := ⟨by decide +kernel⟩
private theorem block435 : Covers 912301120 914398272 :=
  covers_seven 912301120 256 4096 precision435 (by decide) (by decide) pass435.down

private def precision436 : ℕ := 0x3233334332553343333432334243412313332342624533322332623243243331313352433124334234312346223354222242322432325424322341324232542234333213243223333333231333132323242424333233524534323226425222222514431333373422332434224322232223323235224223443322232225332232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass436 : PLift (vtest7 914398272 256 4096 precision436 = true) := ⟨by decide +kernel⟩
private theorem block436 : Covers 914398272 916495424 :=
  covers_seven 914398272 256 4096 precision436 (by decide) (by decide) pass436.down

private def precision437 : ℕ := 0x3234424423434443423233243235633232233224432263233244352526235332223323345242246432322323443531433344233233432432342232313224332332342433243433222324223432334242432244442222552425432533433223323522333522233532332231426252332342253542322428353235353332333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass437 : PLift (vtest7 916495424 256 4096 precision437 = true) := ⟨by decide +kernel⟩
private theorem block437 : Covers 916495424 918592576 :=
  covers_seven 916495424 256 4096 precision437 (by decide) (by decide) pass437.down

private def precision438 : ℕ := 0x4234332244322232223523233222335533543443225333322323337222353323334322234245323232326234242333233234323323343224213233353323343323354463432262233432322242322343453314225335464425222335333622223223624522245432323233233333443432533323254325321333343424323335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass438 : PLift (vtest7 918592576 256 4096 precision438 = true) := ⟨by decide +kernel⟩
private theorem block438 : Covers 918592576 920689728 :=
  covers_seven 918592576 256 4096 precision438 (by decide) (by decide) pass438.down

private def precision439 : ℕ := 0x3223323333333243334334363333323224542322544233323222323454232232321332333223432433323423312334333243323233243223363224334334332233352322324333433743333325533224243231232233222243332343355244333242334433221333335323453242563253413343432454412432323223432444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass439 : PLift (vtest7 920689728 256 4096 precision439 = true) := ⟨by decide +kernel⟩
private theorem block439 : Covers 920689728 922786880 :=
  covers_seven 920689728 256 4096 precision439 (by decide) (by decide) pass439.down

private def precision440 : ℕ := 0x2344342272354243232424433434234433321443532223232332256223433232342332233333325472543233142223433333642334422363232433223333243234233254322622533333252333233313432343334232232323323233244243233633332235433375223323423513342422334323623233333232222224332263
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass440 : PLift (vtest7 922786880 256 4096 precision440 = true) := ⟨by decide +kernel⟩
private theorem block440 : Covers 922786880 924884032 :=
  covers_seven 922786880 256 4096 precision440 (by decide) (by decide) pass440.down

private def precision441 : ℕ := 0x2223323264233324332426333222144463242343232364322233233242333535233423422333323323534332334245343333333232222233232233342433332343233232323323341323332233334323524315425243444343233333333442224332237422333344433223333432223323422332335333333425422333834243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass441 : PLift (vtest7 924884032 256 4096 precision441 = true) := ⟨by decide +kernel⟩
private theorem block441 : Covers 924884032 926981184 :=
  covers_seven 924884032 256 4096 precision441 (by decide) (by decide) pass441.down

private def precision442 : ℕ := 0x3234332325335443434344562425362423232322234343432365433233333434222333332523633443234234232633232463323333536333335234224833332622334334233532333233272335543572343224444452332322331323432543332324423633234333223313344335433224243532433243443223233433342233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass442 : PLift (vtest7 926981184 256 4096 precision442 = true) := ⟨by decide +kernel⟩
private theorem block442 : Covers 926981184 929078336 :=
  covers_seven 926981184 256 4096 precision442 (by decide) (by decide) pass442.down

private def precision443 : ℕ := 0x3333323224335533233534232233232212243133343322433273333223424224242531333322353454243132622352343432343323325333244324333313352226334323543224253333234331432334241222434224233432333443241234243435563232342432323323333224223432224442423423433424232243433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass443 : PLift (vtest7 929078336 256 4096 precision443 = true) := ⟨by decide +kernel⟩
private theorem block443 : Covers 929078336 931175488 :=
  covers_seven 929078336 256 4096 precision443 (by decide) (by decide) pass443.down

private def precision444 : ℕ := 0x3332353323224433435434124123222322223566245322433653332352342226235334555332352343344133542332424333323322133423336324332343332244333452333453344253222234323132333324413225344326323343333332213222233433242233233432334334322342232324525243333344333333335354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass444 : PLift (vtest7 931175488 256 4096 precision444 = true) := ⟨by decide +kernel⟩
private theorem block444 : Covers 931175488 933272640 :=
  covers_seven 931175488 256 4096 precision444 (by decide) (by decide) pass444.down

private def precision445 : ℕ := 0x2232124433364324332242321333232422326244322332232235324547532224142333336332332452243333322333456342433532233423334343324341224123332235222324325253533244333322332236333333224326532332533343332323325432443453322332333333332434447242324333423232243333442422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass445 : PLift (vtest7 933272640 256 4096 precision445 = true) := ⟨by decide +kernel⟩
private theorem block445 : Covers 933272640 935369792 :=
  covers_seven 933272640 256 4096 precision445 (by decide) (by decide) pass445.down

private def precision446 : ℕ := 0x3233333443343422434335423232133263433332343213242324233864333235552243534422436243422322744422432432225322422223333326332433322433533342542223234343224233346224422542525522322234334233352233243222213223344423222424432444323452233344322331233333523224224534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass446 : PLift (vtest7 935369792 256 4096 precision446 = true) := ⟨by decide +kernel⟩
private theorem block446 : Covers 935369792 937466944 :=
  covers_seven 935369792 256 4096 precision446 (by decide) (by decide) pass446.down

private def precision447 : ℕ := 0x3313634233233336542332333431422262242352234243453332253233322334123453422333234535242353323332534553342252243343223362323453334223323342334346321422445323323323432444223335334333432352224534442222433633334332244324425243544242342252623234325332243343334236
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass447 : PLift (vtest7 937466944 256 4096 precision447 = true) := ⟨by decide +kernel⟩
private theorem block447 : Covers 937466944 939564096 :=
  covers_seven 937466944 256 4096 precision447 (by decide) (by decide) pass447.down

private def precision448 : ℕ := 0x3433234345333432334244524334341553234543332423523223323275223343212443332312553232223233312233332133244354324223233343253233232321431243242333123323432322263342224322332334445323344322233353232642323322232123343532233434435223232354246342342421334232223232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass448 : PLift (vtest7 939564096 256 4096 precision448 = true) := ⟨by decide +kernel⟩
private theorem block448 : Covers 939564096 941661248 :=
  covers_seven 939564096 256 4096 precision448 (by decide) (by decide) pass448.down

private def precision449 : ℕ := 0x4222143353423533332222336453333332363234512643443233222432442432452441335232335232354223375432224323222323333273333242233233343334433252233323323322332232427324134324332223224433323448455333224233433224333244434342143335323322233334425233345424323631353323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass449 : PLift (vtest7 941661248 256 4096 precision449 = true) := ⟨by decide +kernel⟩
private theorem block449 : Covers 941661248 943758400 :=
  covers_seven 941661248 256 4096 precision449 (by decide) (by decide) pass449.down

private def precision450 : ℕ := 0x3333242433323324343223323325323323222312433234241314234224422324222243334432243234223431336243333343347223222432253324323333442333342455253233432242323343233335325242422443342442323623342223244433323332232352323333333322243543323264324253533536332224332245
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass450 : PLift (vtest7 943758400 256 4096 precision450 = true) := ⟨by decide +kernel⟩
private theorem block450 : Covers 943758400 945855552 :=
  covers_seven 943758400 256 4096 precision450 (by decide) (by decide) pass450.down

private def precision451 : ℕ := 0x2343222334335524333422334332333322333233343323434423242224443232244342422442244342323443324235224213323323453423233233233232523324332232223332322233422323354323334531232322232653323223433233134234424225332323244333233332322342443423522323434354325333242333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass451 : PLift (vtest7 945855552 256 4096 precision451 = true) := ⟨by decide +kernel⟩
private theorem block451 : Covers 945855552 947952704 :=
  covers_seven 945855552 256 4096 precision451 (by decide) (by decide) pass451.down

private def precision452 : ℕ := 0x23333322535222333333343322353625345332243232635243243434234344343322223323424324232333342333233333323222353232245224433532324342234144223454233243423323232232243353323a3346243243332143323222333373322423334333433433325452432343342233433334353424323223224423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass452 : PLift (vtest7 947952704 256 4096 precision452 = true) := ⟨by decide +kernel⟩
private theorem block452 : Covers 947952704 950049856 :=
  covers_seven 947952704 256 4096 precision452 (by decide) (by decide) pass452.down

private def precision453 : ℕ := 0x3255332343327442354342323344322442533244444223333233342344413322422433633455322633222324422233344552222223322223223523224342333432365343441324223343332422222535243353363332312335423234633332222332443243332613133242243223363323232333134224233533233234462261
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass453 : PLift (vtest7 950049856 256 4096 precision453 = true) := ⟨by decide +kernel⟩
private theorem block453 : Covers 950049856 952147008 :=
  covers_seven 950049856 256 4096 precision453 (by decide) (by decide) pass453.down

private def precision454 : ℕ := 0x2332242334343333334332323334244234342424334446444334214453535323323232333353232323343337342234425234332344223226423224322233324325423222324222232554433323233344342413322341425323335332234433423343241223324232322224434234434323423352223343322343342442235333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass454 : PLift (vtest7 952147008 256 4096 precision454 = true) := ⟨by decide +kernel⟩
private theorem block454 : Covers 952147008 954244160 :=
  covers_seven 952147008 256 4096 precision454 (by decide) (by decide) pass454.down

private def precision455 : ℕ := 0x3225332323432332132324283242132343332422222333432532231232323332323323333323423333232523344344352322223432323265323433322343324432241433323523332332543253442435534343224343534433334243256331322342423533232342433442416343244235444322343453335223226432324325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass455 : PLift (vtest7 954244160 256 4096 precision455 = true) := ⟨by decide +kernel⟩
private theorem block455 : Covers 954244160 956341312 :=
  covers_seven 954244160 256 4096 precision455 (by decide) (by decide) pass455.down

private def precision456 : ℕ := 0x3323435232345424344562332444333332333233322322323224233243443522242433325333344232323443333433443342333233243446323341225433232423322633232522342324333242333344522234343222312234422533233445222225423423332433342326432232233232238336455333222233342422422233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass456 : PLift (vtest7 956341312 256 4096 precision456 = true) := ⟨by decide +kernel⟩
private theorem block456 : Covers 956341312 958438464 :=
  covers_seven 956341312 256 4096 precision456 (by decide) (by decide) pass456.down

private def precision457 : ℕ := 0x3233443342412222323213332233243433323222331343333335433153423233622233226333423322433425322133233323212433343334454524544631434223441333234332333326433232433423333434451242344423333343233322733323343352233343323333523333332332343374323323233323332333332233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass457 : PLift (vtest7 958438464 256 4096 precision457 = true) := ⟨by decide +kernel⟩
private theorem block457 : Covers 958438464 960535616 :=
  covers_seven 958438464 256 4096 precision457 (by decide) (by decide) pass457.down

private def precision458 : ℕ := 0x4425242423313123232432243533333242335333324234322442232243335224322323431544343345332323545443221223332343233744262253533333342242334323323233324532634226444324323223343323233422432222532523333224434333325443344223523352334324423324333243423232242223332344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass458 : PLift (vtest7 960535616 256 4096 precision458 = true) := ⟨by decide +kernel⟩
private theorem block458 : Covers 960535616 962632768 :=
  covers_seven 960535616 256 4096 precision458 (by decide) (by decide) pass458.down

private def precision459 : ℕ := 0x2333432333433534123424142523422252234425343233274333322123444233135243333333334223423322342323243442233233223323352335344334623425342324323253322445333435434232424355223432242322433362423244323336422333324322333321233323312222332433242232343332332353351335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass459 : PLift (vtest7 962632768 256 4096 precision459 = true) := ⟨by decide +kernel⟩
private theorem block459 : Covers 962632768 964729920 :=
  covers_seven 962632768 256 4096 precision459 (by decide) (by decide) pass459.down

private def precision460 : ℕ := 0x2322333233351233421332425437455341634232332233323232532342334443332634335332233253524243326424633462622456354534222432222353343223534433244334322233255322334235333343254433323325293342423424344244243634522733244433335231334332432433332233352432232322222333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass460 : PLift (vtest7 964729920 256 4096 precision460 = true) := ⟨by decide +kernel⟩
private theorem block460 : Covers 964729920 966827072 :=
  covers_seven 964729920 256 4096 precision460 (by decide) (by decide) pass460.down

private def precision461 : ℕ := 0x3433323522352253334223343343242234343223244434323426233444225222263322336263331333243323232423433313232733236233223224223342233442334223242252341433234453333335332432432424144236238433333335322234423333324433232333343232543423442432332341452433414343212443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass461 : PLift (vtest7 966827072 256 4096 precision461 = true) := ⟨by decide +kernel⟩
private theorem block461 : Covers 966827072 968924224 :=
  covers_seven 966827072 256 4096 precision461 (by decide) (by decide) pass461.down

private def precision462 : ℕ := 0x2236433332244332334333223413432443242553234322533152332222433332564334232333334632232422344222323423233423423312223464252423412434332223332232313423323433223227273243433323232223372312212325533334333233545535432232334232333224222233346334233323332224433233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass462 : PLift (vtest7 968924224 256 4096 precision462 = true) := ⟨by decide +kernel⟩
private theorem block462 : Covers 968924224 971021376 :=
  covers_seven 968924224 256 4096 precision462 (by decide) (by decide) pass462.down

private def precision463 : ℕ := 0x3623324544535331233346232434345434233323474332334231323352235563335334324144332452322532333334333424333633322223532533225124522533323423433352336313542331642442443333234333223222534331323223322434224233224242232434244424333322334342542322224344233234634232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass463 : PLift (vtest7 971021376 256 4096 precision463 = true) := ⟨by decide +kernel⟩
private theorem block463 : Covers 971021376 973118528 :=
  covers_seven 971021376 256 4096 precision463 (by decide) (by decide) pass463.down

private def precision464 : ℕ := 0x3442533253233143232134236323323352524533333343323273233422422344232234523222545232112233232222522522342242334334543523323332323333232343312323353232643333333335245335434422323332532232344233224343333443543223233324432323334534345322243535344312423222332322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass464 : PLift (vtest7 973118528 256 4096 precision464 = true) := ⟨by decide +kernel⟩
private theorem block464 : Covers 973118528 975215680 :=
  covers_seven 973118528 256 4096 precision464 (by decide) (by decide) pass464.down

private def precision465 : ℕ := 0x4333252335323242233424333234133335232424223332234463733443325332265236221323232342233264443236441332233524242332233242332437122322322233422432333223933333336314333234324254331331322244224324222433325323223243522232443543243333322447533343543224612332333242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass465 : PLift (vtest7 975215680 256 4096 precision465 = true) := ⟨by decide +kernel⟩
private theorem block465 : Covers 975215680 977312832 :=
  covers_seven 975215680 256 4096 precision465 (by decide) (by decide) pass465.down

private def precision466 : ℕ := 0x3332434342533222332222243323222333223633253643354332332344232333423535224254523342324225324244223254343233424343332333324243553223334243323324322334243343347235232423343325223332232332314223353226233443343324324443433232236352731623532524343323443424232433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass466 : PLift (vtest7 977312832 256 4096 precision466 = true) := ⟨by decide +kernel⟩
private theorem block466 : Covers 977312832 979409984 :=
  covers_seven 977312832 256 4096 precision466 (by decide) (by decide) pass466.down

private def precision467 : ℕ := 0x3434224334234224424522342523345444442242132442233332333322344224442453324324536632632422543232234333625223433332332352333242333453462532323533432354323325423332324333533323242321223332343535223323322233633232332233333233324243323234234252234334423335352253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass467 : PLift (vtest7 979409984 256 4096 precision467 = true) := ⟨by decide +kernel⟩
private theorem block467 : Covers 979409984 981507136 :=
  covers_seven 979409984 256 4096 precision467 (by decide) (by decide) pass467.down

private def precision468 : ℕ := 0x2223344524422315352345234332342524343222533433334223123324333234324344322245436334343323313254222222332233232253243442342223423242224223243324231242342323524433242243243435432423334632324253244432533324333233334343432322334332222224244243332532233253324333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass468 : PLift (vtest7 981507136 256 4096 precision468 = true) := ⟨by decide +kernel⟩
private theorem block468 : Covers 981507136 983604288 :=
  covers_seven 981507136 256 4096 precision468 (by decide) (by decide) pass468.down

private def precision469 : ℕ := 0x3444435544324323232333323635332223233333233232322732525235433342324222234324233325232223233224342343233242324242222363323252343244322234324224354423423342433335332433333533432344224342232423333332324452233532522242432212345336331433423333264134522422343425
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass469 : PLift (vtest7 983604288 256 4096 precision469 = true) := ⟨by decide +kernel⟩
private theorem block469 : Covers 983604288 985701440 :=
  covers_seven 983604288 256 4096 precision469 (by decide) (by decide) pass469.down

private def precision470 : ℕ := 0x4233234244323333442332223452433233432423323273334534363343423324213242233254323326423243233222234554135452444323233342333224322424232333432222643342434222344323332222232632334454235222332223533324233423444323234443332153334364433332432233333334333323464412
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass470 : PLift (vtest7 985701440 256 4096 precision470 = true) := ⟨by decide +kernel⟩
private theorem block470 : Covers 985701440 987798592 :=
  covers_seven 985701440 256 4096 precision470 (by decide) (by decide) pass470.down

private def precision471 : ℕ := 0x3231352432465233433322264333444243322332334243425343436343333341353222423332433322332143442243343432342222322442122222333322552223324233214323354334222532322362235333223412424132442323243333322522223222223342224223233232341224532342232534334334224233355332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass471 : PLift (vtest7 987798592 256 4096 precision471 = true) := ⟨by decide +kernel⟩
private theorem block471 : Covers 987798592 989895744 :=
  covers_seven 987798592 256 4096 precision471 (by decide) (by decide) pass471.down

private def precision472 : ℕ := 0x2431234412223232522254222332242343231333233431332451452352343232532532252332334322332242335332323513343232443326233354235322334324332322243332133224323234346444232322333232222235422522442322233233423224423352362222333344122412522332225323222334331233335334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass472 : PLift (vtest7 989895744 256 4096 precision472 = true) := ⟨by decide +kernel⟩
private theorem block472 : Covers 989895744 991992896 :=
  covers_seven 989895744 256 4096 precision472 (by decide) (by decide) pass472.down

private def precision473 : ℕ := 0x2323524434332334323343332324433433232433423314313422343222244322232434326323344223343223532343363353524232143322344223232243222233333332333233422322432433334435423233312313232232223334244323233132352332334443342334321333233234113233233553423233322344532243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass473 : PLift (vtest7 991992896 256 4096 precision473 = true) := ⟨by decide +kernel⟩
private theorem block473 : Covers 991992896 994090048 :=
  covers_seven 991992896 256 4096 precision473 (by decide) (by decide) pass473.down

private def precision474 : ℕ := 0x4523332253222322345422232333442643442144334233433334522231134342232222242334231437422343236442333223423442433446343342352313252333233234334352324322344323253334322323472334334323343633522225354253333254334332332522455322223239533232623253223463352423442343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass474 : PLift (vtest7 994090048 256 4096 precision474 = true) := ⟨by decide +kernel⟩
private theorem block474 : Covers 994090048 996187200 :=
  covers_seven 994090048 256 4096 precision474 (by decide) (by decide) pass474.down

private def precision475 : ℕ := 0x2433223322222222233263422323423223225334232332326323534132433333242523223334334633422232344223324243552222252223332444326224322343343252332323433432323322232213318453312225322432234124332323233333452334453343234322632433232136234332242432333332543325323224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass475 : PLift (vtest7 996187200 256 4096 precision475 = true) := ⟨by decide +kernel⟩
private theorem block475 : Covers 996187200 998284352 :=
  covers_seven 996187200 256 4096 precision475 (by decide) (by decide) pass475.down

private def precision476 : ℕ := 0x63332362332323443322338412633214334313223432425223344332232264313243233436233326321331332433223234334333222621335424525223222323344354332433233224336433263222524331243342232364336543334324323422323323444323632322452132354323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass476 : PLift (vtest7 998284352 224 4096 precision476 = true) := ⟨by decide +kernel⟩
private theorem block476 : Covers 998284352 1000119360 :=
  covers_seven 998284352 224 4096 precision476 (by decide) (by decide) pass476.down

private theorem cover40000to4234304 : Covers 40000 4234304 := covers_join block0 block1
private theorem cover4234304to8428608 : Covers 4234304 8428608 := covers_join block2 block3
private theorem cover8428608to12622912 : Covers 8428608 12622912 := covers_join block4 block5
private theorem cover12622912to16817216 : Covers 12622912 16817216 := covers_join block6 block7
private theorem cover16817216to21011520 : Covers 16817216 21011520 := covers_join block8 block9
private theorem cover21011520to25205824 : Covers 21011520 25205824 := covers_join block10 block11
private theorem cover25205824to29400128 : Covers 25205824 29400128 := covers_join block12 block13
private theorem cover29400128to33594432 : Covers 29400128 33594432 := covers_join block14 block15
private theorem cover33594432to37788736 : Covers 33594432 37788736 := covers_join block16 block17
private theorem cover37788736to41983040 : Covers 37788736 41983040 := covers_join block18 block19
private theorem cover41983040to46177344 : Covers 41983040 46177344 := covers_join block20 block21
private theorem cover46177344to50371648 : Covers 46177344 50371648 := covers_join block22 block23
private theorem cover50371648to54565952 : Covers 50371648 54565952 := covers_join block24 block25
private theorem cover54565952to58760256 : Covers 54565952 58760256 := covers_join block26 block27
private theorem cover58760256to62954560 : Covers 58760256 62954560 := covers_join block28 block29
private theorem cover62954560to67148864 : Covers 62954560 67148864 := covers_join block30 block31
private theorem cover67148864to71343168 : Covers 67148864 71343168 := covers_join block32 block33
private theorem cover71343168to75537472 : Covers 71343168 75537472 := covers_join block34 block35
private theorem cover75537472to79731776 : Covers 75537472 79731776 := covers_join block36 block37
private theorem cover79731776to83926080 : Covers 79731776 83926080 := covers_join block38 block39
private theorem cover83926080to88120384 : Covers 83926080 88120384 := covers_join block40 block41
private theorem cover88120384to92314688 : Covers 88120384 92314688 := covers_join block42 block43
private theorem cover92314688to96508992 : Covers 92314688 96508992 := covers_join block44 block45
private theorem cover96508992to100703296 : Covers 96508992 100703296 := covers_join block46 block47
private theorem cover100703296to104897600 : Covers 100703296 104897600 := covers_join block48 block49
private theorem cover104897600to109091904 : Covers 104897600 109091904 := covers_join block50 block51
private theorem cover109091904to113286208 : Covers 109091904 113286208 := covers_join block52 block53
private theorem cover113286208to117480512 : Covers 113286208 117480512 := covers_join block54 block55
private theorem cover117480512to121674816 : Covers 117480512 121674816 := covers_join block56 block57
private theorem cover121674816to125869120 : Covers 121674816 125869120 := covers_join block58 block59
private theorem cover125869120to130063424 : Covers 125869120 130063424 := covers_join block60 block61
private theorem cover130063424to134257728 : Covers 130063424 134257728 := covers_join block62 block63
private theorem cover134257728to138452032 : Covers 134257728 138452032 := covers_join block64 block65
private theorem cover138452032to142646336 : Covers 138452032 142646336 := covers_join block66 block67
private theorem cover142646336to146840640 : Covers 142646336 146840640 := covers_join block68 block69
private theorem cover146840640to151034944 : Covers 146840640 151034944 := covers_join block70 block71
private theorem cover151034944to155229248 : Covers 151034944 155229248 := covers_join block72 block73
private theorem cover155229248to159423552 : Covers 155229248 159423552 := covers_join block74 block75
private theorem cover159423552to163617856 : Covers 159423552 163617856 := covers_join block76 block77
private theorem cover163617856to167812160 : Covers 163617856 167812160 := covers_join block78 block79
private theorem cover167812160to172006464 : Covers 167812160 172006464 := covers_join block80 block81
private theorem cover172006464to176200768 : Covers 172006464 176200768 := covers_join block82 block83
private theorem cover176200768to180395072 : Covers 176200768 180395072 := covers_join block84 block85
private theorem cover180395072to184589376 : Covers 180395072 184589376 := covers_join block86 block87
private theorem cover184589376to188783680 : Covers 184589376 188783680 := covers_join block88 block89
private theorem cover188783680to192977984 : Covers 188783680 192977984 := covers_join block90 block91
private theorem cover192977984to197172288 : Covers 192977984 197172288 := covers_join block92 block93
private theorem cover197172288to201366592 : Covers 197172288 201366592 := covers_join block94 block95
private theorem cover201366592to205560896 : Covers 201366592 205560896 := covers_join block96 block97
private theorem cover205560896to209755200 : Covers 205560896 209755200 := covers_join block98 block99
private theorem cover209755200to213949504 : Covers 209755200 213949504 := covers_join block100 block101
private theorem cover213949504to218143808 : Covers 213949504 218143808 := covers_join block102 block103
private theorem cover218143808to222338112 : Covers 218143808 222338112 := covers_join block104 block105
private theorem cover222338112to226532416 : Covers 222338112 226532416 := covers_join block106 block107
private theorem cover226532416to230726720 : Covers 226532416 230726720 := covers_join block108 block109
private theorem cover230726720to234921024 : Covers 230726720 234921024 := covers_join block110 block111
private theorem cover234921024to239115328 : Covers 234921024 239115328 := covers_join block112 block113
private theorem cover239115328to243309632 : Covers 239115328 243309632 := covers_join block114 block115
private theorem cover243309632to247503936 : Covers 243309632 247503936 := covers_join block116 block117
private theorem cover247503936to251698240 : Covers 247503936 251698240 := covers_join block118 block119
private theorem cover251698240to255892544 : Covers 251698240 255892544 := covers_join block120 block121
private theorem cover255892544to260086848 : Covers 255892544 260086848 := covers_join block122 block123
private theorem cover260086848to264281152 : Covers 260086848 264281152 := covers_join block124 block125
private theorem cover264281152to268475456 : Covers 264281152 268475456 := covers_join block126 block127
private theorem cover268475456to272669760 : Covers 268475456 272669760 := covers_join block128 block129
private theorem cover272669760to276864064 : Covers 272669760 276864064 := covers_join block130 block131
private theorem cover276864064to281058368 : Covers 276864064 281058368 := covers_join block132 block133
private theorem cover281058368to285252672 : Covers 281058368 285252672 := covers_join block134 block135
private theorem cover285252672to289446976 : Covers 285252672 289446976 := covers_join block136 block137
private theorem cover289446976to293641280 : Covers 289446976 293641280 := covers_join block138 block139
private theorem cover293641280to297835584 : Covers 293641280 297835584 := covers_join block140 block141
private theorem cover297835584to302029888 : Covers 297835584 302029888 := covers_join block142 block143
private theorem cover302029888to306224192 : Covers 302029888 306224192 := covers_join block144 block145
private theorem cover306224192to310418496 : Covers 306224192 310418496 := covers_join block146 block147
private theorem cover310418496to314612800 : Covers 310418496 314612800 := covers_join block148 block149
private theorem cover314612800to318807104 : Covers 314612800 318807104 := covers_join block150 block151
private theorem cover318807104to323001408 : Covers 318807104 323001408 := covers_join block152 block153
private theorem cover323001408to327195712 : Covers 323001408 327195712 := covers_join block154 block155
private theorem cover327195712to331390016 : Covers 327195712 331390016 := covers_join block156 block157
private theorem cover331390016to335584320 : Covers 331390016 335584320 := covers_join block158 block159
private theorem cover335584320to339778624 : Covers 335584320 339778624 := covers_join block160 block161
private theorem cover339778624to343972928 : Covers 339778624 343972928 := covers_join block162 block163
private theorem cover343972928to348167232 : Covers 343972928 348167232 := covers_join block164 block165
private theorem cover348167232to352361536 : Covers 348167232 352361536 := covers_join block166 block167
private theorem cover352361536to356555840 : Covers 352361536 356555840 := covers_join block168 block169
private theorem cover356555840to360750144 : Covers 356555840 360750144 := covers_join block170 block171
private theorem cover360750144to364944448 : Covers 360750144 364944448 := covers_join block172 block173
private theorem cover364944448to369138752 : Covers 364944448 369138752 := covers_join block174 block175
private theorem cover369138752to373333056 : Covers 369138752 373333056 := covers_join block176 block177
private theorem cover373333056to377527360 : Covers 373333056 377527360 := covers_join block178 block179
private theorem cover377527360to381721664 : Covers 377527360 381721664 := covers_join block180 block181
private theorem cover381721664to385915968 : Covers 381721664 385915968 := covers_join block182 block183
private theorem cover385915968to390110272 : Covers 385915968 390110272 := covers_join block184 block185
private theorem cover390110272to394304576 : Covers 390110272 394304576 := covers_join block186 block187
private theorem cover394304576to398498880 : Covers 394304576 398498880 := covers_join block188 block189
private theorem cover398498880to402693184 : Covers 398498880 402693184 := covers_join block190 block191
private theorem cover402693184to406887488 : Covers 402693184 406887488 := covers_join block192 block193
private theorem cover406887488to411081792 : Covers 406887488 411081792 := covers_join block194 block195
private theorem cover411081792to415276096 : Covers 411081792 415276096 := covers_join block196 block197
private theorem cover415276096to419470400 : Covers 415276096 419470400 := covers_join block198 block199
private theorem cover419470400to423664704 : Covers 419470400 423664704 := covers_join block200 block201
private theorem cover423664704to427859008 : Covers 423664704 427859008 := covers_join block202 block203
private theorem cover427859008to432053312 : Covers 427859008 432053312 := covers_join block204 block205
private theorem cover432053312to436247616 : Covers 432053312 436247616 := covers_join block206 block207
private theorem cover436247616to440441920 : Covers 436247616 440441920 := covers_join block208 block209
private theorem cover440441920to444636224 : Covers 440441920 444636224 := covers_join block210 block211
private theorem cover444636224to448830528 : Covers 444636224 448830528 := covers_join block212 block213
private theorem cover448830528to453024832 : Covers 448830528 453024832 := covers_join block214 block215
private theorem cover453024832to457219136 : Covers 453024832 457219136 := covers_join block216 block217
private theorem cover457219136to461413440 : Covers 457219136 461413440 := covers_join block218 block219
private theorem cover461413440to465607744 : Covers 461413440 465607744 := covers_join block220 block221
private theorem cover465607744to469802048 : Covers 465607744 469802048 := covers_join block222 block223
private theorem cover469802048to473996352 : Covers 469802048 473996352 := covers_join block224 block225
private theorem cover473996352to478190656 : Covers 473996352 478190656 := covers_join block226 block227
private theorem cover478190656to482384960 : Covers 478190656 482384960 := covers_join block228 block229
private theorem cover482384960to486579264 : Covers 482384960 486579264 := covers_join block230 block231
private theorem cover486579264to490773568 : Covers 486579264 490773568 := covers_join block232 block233
private theorem cover490773568to494967872 : Covers 490773568 494967872 := covers_join block234 block235
private theorem cover494967872to499162176 : Covers 494967872 499162176 := covers_join block236 block237
private theorem cover499162176to503356480 : Covers 499162176 503356480 := covers_join block238 block239
private theorem cover503356480to507550784 : Covers 503356480 507550784 := covers_join block240 block241
private theorem cover507550784to511745088 : Covers 507550784 511745088 := covers_join block242 block243
private theorem cover511745088to515939392 : Covers 511745088 515939392 := covers_join block244 block245
private theorem cover515939392to520133696 : Covers 515939392 520133696 := covers_join block246 block247
private theorem cover520133696to524328000 : Covers 520133696 524328000 := covers_join block248 block249
private theorem cover524328000to528522304 : Covers 524328000 528522304 := covers_join block250 block251
private theorem cover528522304to532716608 : Covers 528522304 532716608 := covers_join block252 block253
private theorem cover532716608to536910912 : Covers 532716608 536910912 := covers_join block254 block255
private theorem cover536910912to541105216 : Covers 536910912 541105216 := covers_join block256 block257
private theorem cover541105216to545299520 : Covers 541105216 545299520 := covers_join block258 block259
private theorem cover545299520to549493824 : Covers 545299520 549493824 := covers_join block260 block261
private theorem cover549493824to553688128 : Covers 549493824 553688128 := covers_join block262 block263
private theorem cover553688128to557882432 : Covers 553688128 557882432 := covers_join block264 block265
private theorem cover557882432to562076736 : Covers 557882432 562076736 := covers_join block266 block267
private theorem cover562076736to566271040 : Covers 562076736 566271040 := covers_join block268 block269
private theorem cover566271040to570465344 : Covers 566271040 570465344 := covers_join block270 block271
private theorem cover570465344to574659648 : Covers 570465344 574659648 := covers_join block272 block273
private theorem cover574659648to578853952 : Covers 574659648 578853952 := covers_join block274 block275
private theorem cover578853952to583048256 : Covers 578853952 583048256 := covers_join block276 block277
private theorem cover583048256to587242560 : Covers 583048256 587242560 := covers_join block278 block279
private theorem cover587242560to591436864 : Covers 587242560 591436864 := covers_join block280 block281
private theorem cover591436864to595631168 : Covers 591436864 595631168 := covers_join block282 block283
private theorem cover595631168to599825472 : Covers 595631168 599825472 := covers_join block284 block285
private theorem cover599825472to604019776 : Covers 599825472 604019776 := covers_join block286 block287
private theorem cover604019776to608214080 : Covers 604019776 608214080 := covers_join block288 block289
private theorem cover608214080to612408384 : Covers 608214080 612408384 := covers_join block290 block291
private theorem cover612408384to616602688 : Covers 612408384 616602688 := covers_join block292 block293
private theorem cover616602688to620796992 : Covers 616602688 620796992 := covers_join block294 block295
private theorem cover620796992to624991296 : Covers 620796992 624991296 := covers_join block296 block297
private theorem cover624991296to629185600 : Covers 624991296 629185600 := covers_join block298 block299
private theorem cover629185600to633379904 : Covers 629185600 633379904 := covers_join block300 block301
private theorem cover633379904to637574208 : Covers 633379904 637574208 := covers_join block302 block303
private theorem cover637574208to641768512 : Covers 637574208 641768512 := covers_join block304 block305
private theorem cover641768512to645962816 : Covers 641768512 645962816 := covers_join block306 block307
private theorem cover645962816to650157120 : Covers 645962816 650157120 := covers_join block308 block309
private theorem cover650157120to654351424 : Covers 650157120 654351424 := covers_join block310 block311
private theorem cover654351424to658545728 : Covers 654351424 658545728 := covers_join block312 block313
private theorem cover658545728to662740032 : Covers 658545728 662740032 := covers_join block314 block315
private theorem cover662740032to666934336 : Covers 662740032 666934336 := covers_join block316 block317
private theorem cover666934336to671128640 : Covers 666934336 671128640 := covers_join block318 block319
private theorem cover671128640to675322944 : Covers 671128640 675322944 := covers_join block320 block321
private theorem cover675322944to679517248 : Covers 675322944 679517248 := covers_join block322 block323
private theorem cover679517248to683711552 : Covers 679517248 683711552 := covers_join block324 block325
private theorem cover683711552to687905856 : Covers 683711552 687905856 := covers_join block326 block327
private theorem cover687905856to692100160 : Covers 687905856 692100160 := covers_join block328 block329
private theorem cover692100160to696294464 : Covers 692100160 696294464 := covers_join block330 block331
private theorem cover696294464to700488768 : Covers 696294464 700488768 := covers_join block332 block333
private theorem cover700488768to704683072 : Covers 700488768 704683072 := covers_join block334 block335
private theorem cover704683072to708877376 : Covers 704683072 708877376 := covers_join block336 block337
private theorem cover708877376to713071680 : Covers 708877376 713071680 := covers_join block338 block339
private theorem cover713071680to717265984 : Covers 713071680 717265984 := covers_join block340 block341
private theorem cover717265984to721460288 : Covers 717265984 721460288 := covers_join block342 block343
private theorem cover721460288to725654592 : Covers 721460288 725654592 := covers_join block344 block345
private theorem cover725654592to729848896 : Covers 725654592 729848896 := covers_join block346 block347
private theorem cover729848896to734043200 : Covers 729848896 734043200 := covers_join block348 block349
private theorem cover734043200to738237504 : Covers 734043200 738237504 := covers_join block350 block351
private theorem cover738237504to742431808 : Covers 738237504 742431808 := covers_join block352 block353
private theorem cover742431808to746626112 : Covers 742431808 746626112 := covers_join block354 block355
private theorem cover746626112to750820416 : Covers 746626112 750820416 := covers_join block356 block357
private theorem cover750820416to755014720 : Covers 750820416 755014720 := covers_join block358 block359
private theorem cover755014720to759209024 : Covers 755014720 759209024 := covers_join block360 block361
private theorem cover759209024to763403328 : Covers 759209024 763403328 := covers_join block362 block363
private theorem cover763403328to767597632 : Covers 763403328 767597632 := covers_join block364 block365
private theorem cover767597632to771791936 : Covers 767597632 771791936 := covers_join block366 block367
private theorem cover771791936to775986240 : Covers 771791936 775986240 := covers_join block368 block369
private theorem cover775986240to780180544 : Covers 775986240 780180544 := covers_join block370 block371
private theorem cover780180544to784374848 : Covers 780180544 784374848 := covers_join block372 block373
private theorem cover784374848to788569152 : Covers 784374848 788569152 := covers_join block374 block375
private theorem cover788569152to792763456 : Covers 788569152 792763456 := covers_join block376 block377
private theorem cover792763456to796957760 : Covers 792763456 796957760 := covers_join block378 block379
private theorem cover796957760to801152064 : Covers 796957760 801152064 := covers_join block380 block381
private theorem cover801152064to805346368 : Covers 801152064 805346368 := covers_join block382 block383
private theorem cover805346368to809540672 : Covers 805346368 809540672 := covers_join block384 block385
private theorem cover809540672to813734976 : Covers 809540672 813734976 := covers_join block386 block387
private theorem cover813734976to817929280 : Covers 813734976 817929280 := covers_join block388 block389
private theorem cover817929280to822123584 : Covers 817929280 822123584 := covers_join block390 block391
private theorem cover822123584to826317888 : Covers 822123584 826317888 := covers_join block392 block393
private theorem cover826317888to830512192 : Covers 826317888 830512192 := covers_join block394 block395
private theorem cover830512192to834706496 : Covers 830512192 834706496 := covers_join block396 block397
private theorem cover834706496to838900800 : Covers 834706496 838900800 := covers_join block398 block399
private theorem cover838900800to843095104 : Covers 838900800 843095104 := covers_join block400 block401
private theorem cover843095104to847289408 : Covers 843095104 847289408 := covers_join block402 block403
private theorem cover847289408to851483712 : Covers 847289408 851483712 := covers_join block404 block405
private theorem cover851483712to855678016 : Covers 851483712 855678016 := covers_join block406 block407
private theorem cover855678016to859872320 : Covers 855678016 859872320 := covers_join block408 block409
private theorem cover859872320to864066624 : Covers 859872320 864066624 := covers_join block410 block411
private theorem cover864066624to868260928 : Covers 864066624 868260928 := covers_join block412 block413
private theorem cover868260928to872455232 : Covers 868260928 872455232 := covers_join block414 block415
private theorem cover872455232to876649536 : Covers 872455232 876649536 := covers_join block416 block417
private theorem cover876649536to880843840 : Covers 876649536 880843840 := covers_join block418 block419
private theorem cover880843840to885038144 : Covers 880843840 885038144 := covers_join block420 block421
private theorem cover885038144to889232448 : Covers 885038144 889232448 := covers_join block422 block423
private theorem cover889232448to893426752 : Covers 889232448 893426752 := covers_join block424 block425
private theorem cover893426752to897621056 : Covers 893426752 897621056 := covers_join block426 block427
private theorem cover897621056to901815360 : Covers 897621056 901815360 := covers_join block428 block429
private theorem cover901815360to906009664 : Covers 901815360 906009664 := covers_join block430 block431
private theorem cover906009664to910203968 : Covers 906009664 910203968 := covers_join block432 block433
private theorem cover910203968to914398272 : Covers 910203968 914398272 := covers_join block434 block435
private theorem cover914398272to918592576 : Covers 914398272 918592576 := covers_join block436 block437
private theorem cover918592576to922786880 : Covers 918592576 922786880 := covers_join block438 block439
private theorem cover922786880to926981184 : Covers 922786880 926981184 := covers_join block440 block441
private theorem cover926981184to931175488 : Covers 926981184 931175488 := covers_join block442 block443
private theorem cover931175488to935369792 : Covers 931175488 935369792 := covers_join block444 block445
private theorem cover935369792to939564096 : Covers 935369792 939564096 := covers_join block446 block447
private theorem cover939564096to943758400 : Covers 939564096 943758400 := covers_join block448 block449
private theorem cover943758400to947952704 : Covers 943758400 947952704 := covers_join block450 block451
private theorem cover947952704to952147008 : Covers 947952704 952147008 := covers_join block452 block453
private theorem cover952147008to956341312 : Covers 952147008 956341312 := covers_join block454 block455
private theorem cover956341312to960535616 : Covers 956341312 960535616 := covers_join block456 block457
private theorem cover960535616to964729920 : Covers 960535616 964729920 := covers_join block458 block459
private theorem cover964729920to968924224 : Covers 964729920 968924224 := covers_join block460 block461
private theorem cover968924224to973118528 : Covers 968924224 973118528 := covers_join block462 block463
private theorem cover973118528to977312832 : Covers 973118528 977312832 := covers_join block464 block465
private theorem cover977312832to981507136 : Covers 977312832 981507136 := covers_join block466 block467
private theorem cover981507136to985701440 : Covers 981507136 985701440 := covers_join block468 block469
private theorem cover985701440to989895744 : Covers 985701440 989895744 := covers_join block470 block471
private theorem cover989895744to994090048 : Covers 989895744 994090048 := covers_join block472 block473
private theorem cover994090048to998284352 : Covers 994090048 998284352 := covers_join block474 block475
private theorem cover40000to8428608 : Covers 40000 8428608 := covers_join cover40000to4234304 cover4234304to8428608
private theorem cover8428608to16817216 : Covers 8428608 16817216 := covers_join cover8428608to12622912 cover12622912to16817216
private theorem cover16817216to25205824 : Covers 16817216 25205824 := covers_join cover16817216to21011520 cover21011520to25205824
private theorem cover25205824to33594432 : Covers 25205824 33594432 := covers_join cover25205824to29400128 cover29400128to33594432
private theorem cover33594432to41983040 : Covers 33594432 41983040 := covers_join cover33594432to37788736 cover37788736to41983040
private theorem cover41983040to50371648 : Covers 41983040 50371648 := covers_join cover41983040to46177344 cover46177344to50371648
private theorem cover50371648to58760256 : Covers 50371648 58760256 := covers_join cover50371648to54565952 cover54565952to58760256
private theorem cover58760256to67148864 : Covers 58760256 67148864 := covers_join cover58760256to62954560 cover62954560to67148864
private theorem cover67148864to75537472 : Covers 67148864 75537472 := covers_join cover67148864to71343168 cover71343168to75537472
private theorem cover75537472to83926080 : Covers 75537472 83926080 := covers_join cover75537472to79731776 cover79731776to83926080
private theorem cover83926080to92314688 : Covers 83926080 92314688 := covers_join cover83926080to88120384 cover88120384to92314688
private theorem cover92314688to100703296 : Covers 92314688 100703296 := covers_join cover92314688to96508992 cover96508992to100703296
private theorem cover100703296to109091904 : Covers 100703296 109091904 := covers_join cover100703296to104897600 cover104897600to109091904
private theorem cover109091904to117480512 : Covers 109091904 117480512 := covers_join cover109091904to113286208 cover113286208to117480512
private theorem cover117480512to125869120 : Covers 117480512 125869120 := covers_join cover117480512to121674816 cover121674816to125869120
private theorem cover125869120to134257728 : Covers 125869120 134257728 := covers_join cover125869120to130063424 cover130063424to134257728
private theorem cover134257728to142646336 : Covers 134257728 142646336 := covers_join cover134257728to138452032 cover138452032to142646336
private theorem cover142646336to151034944 : Covers 142646336 151034944 := covers_join cover142646336to146840640 cover146840640to151034944
private theorem cover151034944to159423552 : Covers 151034944 159423552 := covers_join cover151034944to155229248 cover155229248to159423552
private theorem cover159423552to167812160 : Covers 159423552 167812160 := covers_join cover159423552to163617856 cover163617856to167812160
private theorem cover167812160to176200768 : Covers 167812160 176200768 := covers_join cover167812160to172006464 cover172006464to176200768
private theorem cover176200768to184589376 : Covers 176200768 184589376 := covers_join cover176200768to180395072 cover180395072to184589376
private theorem cover184589376to192977984 : Covers 184589376 192977984 := covers_join cover184589376to188783680 cover188783680to192977984
private theorem cover192977984to201366592 : Covers 192977984 201366592 := covers_join cover192977984to197172288 cover197172288to201366592
private theorem cover201366592to209755200 : Covers 201366592 209755200 := covers_join cover201366592to205560896 cover205560896to209755200
private theorem cover209755200to218143808 : Covers 209755200 218143808 := covers_join cover209755200to213949504 cover213949504to218143808
private theorem cover218143808to226532416 : Covers 218143808 226532416 := covers_join cover218143808to222338112 cover222338112to226532416
private theorem cover226532416to234921024 : Covers 226532416 234921024 := covers_join cover226532416to230726720 cover230726720to234921024
private theorem cover234921024to243309632 : Covers 234921024 243309632 := covers_join cover234921024to239115328 cover239115328to243309632
private theorem cover243309632to251698240 : Covers 243309632 251698240 := covers_join cover243309632to247503936 cover247503936to251698240
private theorem cover251698240to260086848 : Covers 251698240 260086848 := covers_join cover251698240to255892544 cover255892544to260086848
private theorem cover260086848to268475456 : Covers 260086848 268475456 := covers_join cover260086848to264281152 cover264281152to268475456
private theorem cover268475456to276864064 : Covers 268475456 276864064 := covers_join cover268475456to272669760 cover272669760to276864064
private theorem cover276864064to285252672 : Covers 276864064 285252672 := covers_join cover276864064to281058368 cover281058368to285252672
private theorem cover285252672to293641280 : Covers 285252672 293641280 := covers_join cover285252672to289446976 cover289446976to293641280
private theorem cover293641280to302029888 : Covers 293641280 302029888 := covers_join cover293641280to297835584 cover297835584to302029888
private theorem cover302029888to310418496 : Covers 302029888 310418496 := covers_join cover302029888to306224192 cover306224192to310418496
private theorem cover310418496to318807104 : Covers 310418496 318807104 := covers_join cover310418496to314612800 cover314612800to318807104
private theorem cover318807104to327195712 : Covers 318807104 327195712 := covers_join cover318807104to323001408 cover323001408to327195712
private theorem cover327195712to335584320 : Covers 327195712 335584320 := covers_join cover327195712to331390016 cover331390016to335584320
private theorem cover335584320to343972928 : Covers 335584320 343972928 := covers_join cover335584320to339778624 cover339778624to343972928
private theorem cover343972928to352361536 : Covers 343972928 352361536 := covers_join cover343972928to348167232 cover348167232to352361536
private theorem cover352361536to360750144 : Covers 352361536 360750144 := covers_join cover352361536to356555840 cover356555840to360750144
private theorem cover360750144to369138752 : Covers 360750144 369138752 := covers_join cover360750144to364944448 cover364944448to369138752
private theorem cover369138752to377527360 : Covers 369138752 377527360 := covers_join cover369138752to373333056 cover373333056to377527360
private theorem cover377527360to385915968 : Covers 377527360 385915968 := covers_join cover377527360to381721664 cover381721664to385915968
private theorem cover385915968to394304576 : Covers 385915968 394304576 := covers_join cover385915968to390110272 cover390110272to394304576
private theorem cover394304576to402693184 : Covers 394304576 402693184 := covers_join cover394304576to398498880 cover398498880to402693184
private theorem cover402693184to411081792 : Covers 402693184 411081792 := covers_join cover402693184to406887488 cover406887488to411081792
private theorem cover411081792to419470400 : Covers 411081792 419470400 := covers_join cover411081792to415276096 cover415276096to419470400
private theorem cover419470400to427859008 : Covers 419470400 427859008 := covers_join cover419470400to423664704 cover423664704to427859008
private theorem cover427859008to436247616 : Covers 427859008 436247616 := covers_join cover427859008to432053312 cover432053312to436247616
private theorem cover436247616to444636224 : Covers 436247616 444636224 := covers_join cover436247616to440441920 cover440441920to444636224
private theorem cover444636224to453024832 : Covers 444636224 453024832 := covers_join cover444636224to448830528 cover448830528to453024832
private theorem cover453024832to461413440 : Covers 453024832 461413440 := covers_join cover453024832to457219136 cover457219136to461413440
private theorem cover461413440to469802048 : Covers 461413440 469802048 := covers_join cover461413440to465607744 cover465607744to469802048
private theorem cover469802048to478190656 : Covers 469802048 478190656 := covers_join cover469802048to473996352 cover473996352to478190656
private theorem cover478190656to486579264 : Covers 478190656 486579264 := covers_join cover478190656to482384960 cover482384960to486579264
private theorem cover486579264to494967872 : Covers 486579264 494967872 := covers_join cover486579264to490773568 cover490773568to494967872
private theorem cover494967872to503356480 : Covers 494967872 503356480 := covers_join cover494967872to499162176 cover499162176to503356480
private theorem cover503356480to511745088 : Covers 503356480 511745088 := covers_join cover503356480to507550784 cover507550784to511745088
private theorem cover511745088to520133696 : Covers 511745088 520133696 := covers_join cover511745088to515939392 cover515939392to520133696
private theorem cover520133696to528522304 : Covers 520133696 528522304 := covers_join cover520133696to524328000 cover524328000to528522304
private theorem cover528522304to536910912 : Covers 528522304 536910912 := covers_join cover528522304to532716608 cover532716608to536910912
private theorem cover536910912to545299520 : Covers 536910912 545299520 := covers_join cover536910912to541105216 cover541105216to545299520
private theorem cover545299520to553688128 : Covers 545299520 553688128 := covers_join cover545299520to549493824 cover549493824to553688128
private theorem cover553688128to562076736 : Covers 553688128 562076736 := covers_join cover553688128to557882432 cover557882432to562076736
private theorem cover562076736to570465344 : Covers 562076736 570465344 := covers_join cover562076736to566271040 cover566271040to570465344
private theorem cover570465344to578853952 : Covers 570465344 578853952 := covers_join cover570465344to574659648 cover574659648to578853952
private theorem cover578853952to587242560 : Covers 578853952 587242560 := covers_join cover578853952to583048256 cover583048256to587242560
private theorem cover587242560to595631168 : Covers 587242560 595631168 := covers_join cover587242560to591436864 cover591436864to595631168
private theorem cover595631168to604019776 : Covers 595631168 604019776 := covers_join cover595631168to599825472 cover599825472to604019776
private theorem cover604019776to612408384 : Covers 604019776 612408384 := covers_join cover604019776to608214080 cover608214080to612408384
private theorem cover612408384to620796992 : Covers 612408384 620796992 := covers_join cover612408384to616602688 cover616602688to620796992
private theorem cover620796992to629185600 : Covers 620796992 629185600 := covers_join cover620796992to624991296 cover624991296to629185600
private theorem cover629185600to637574208 : Covers 629185600 637574208 := covers_join cover629185600to633379904 cover633379904to637574208
private theorem cover637574208to645962816 : Covers 637574208 645962816 := covers_join cover637574208to641768512 cover641768512to645962816
private theorem cover645962816to654351424 : Covers 645962816 654351424 := covers_join cover645962816to650157120 cover650157120to654351424
private theorem cover654351424to662740032 : Covers 654351424 662740032 := covers_join cover654351424to658545728 cover658545728to662740032
private theorem cover662740032to671128640 : Covers 662740032 671128640 := covers_join cover662740032to666934336 cover666934336to671128640
private theorem cover671128640to679517248 : Covers 671128640 679517248 := covers_join cover671128640to675322944 cover675322944to679517248
private theorem cover679517248to687905856 : Covers 679517248 687905856 := covers_join cover679517248to683711552 cover683711552to687905856
private theorem cover687905856to696294464 : Covers 687905856 696294464 := covers_join cover687905856to692100160 cover692100160to696294464
private theorem cover696294464to704683072 : Covers 696294464 704683072 := covers_join cover696294464to700488768 cover700488768to704683072
private theorem cover704683072to713071680 : Covers 704683072 713071680 := covers_join cover704683072to708877376 cover708877376to713071680
private theorem cover713071680to721460288 : Covers 713071680 721460288 := covers_join cover713071680to717265984 cover717265984to721460288
private theorem cover721460288to729848896 : Covers 721460288 729848896 := covers_join cover721460288to725654592 cover725654592to729848896
private theorem cover729848896to738237504 : Covers 729848896 738237504 := covers_join cover729848896to734043200 cover734043200to738237504
private theorem cover738237504to746626112 : Covers 738237504 746626112 := covers_join cover738237504to742431808 cover742431808to746626112
private theorem cover746626112to755014720 : Covers 746626112 755014720 := covers_join cover746626112to750820416 cover750820416to755014720
private theorem cover755014720to763403328 : Covers 755014720 763403328 := covers_join cover755014720to759209024 cover759209024to763403328
private theorem cover763403328to771791936 : Covers 763403328 771791936 := covers_join cover763403328to767597632 cover767597632to771791936
private theorem cover771791936to780180544 : Covers 771791936 780180544 := covers_join cover771791936to775986240 cover775986240to780180544
private theorem cover780180544to788569152 : Covers 780180544 788569152 := covers_join cover780180544to784374848 cover784374848to788569152
private theorem cover788569152to796957760 : Covers 788569152 796957760 := covers_join cover788569152to792763456 cover792763456to796957760
private theorem cover796957760to805346368 : Covers 796957760 805346368 := covers_join cover796957760to801152064 cover801152064to805346368
private theorem cover805346368to813734976 : Covers 805346368 813734976 := covers_join cover805346368to809540672 cover809540672to813734976
private theorem cover813734976to822123584 : Covers 813734976 822123584 := covers_join cover813734976to817929280 cover817929280to822123584
private theorem cover822123584to830512192 : Covers 822123584 830512192 := covers_join cover822123584to826317888 cover826317888to830512192
private theorem cover830512192to838900800 : Covers 830512192 838900800 := covers_join cover830512192to834706496 cover834706496to838900800
private theorem cover838900800to847289408 : Covers 838900800 847289408 := covers_join cover838900800to843095104 cover843095104to847289408
private theorem cover847289408to855678016 : Covers 847289408 855678016 := covers_join cover847289408to851483712 cover851483712to855678016
private theorem cover855678016to864066624 : Covers 855678016 864066624 := covers_join cover855678016to859872320 cover859872320to864066624
private theorem cover864066624to872455232 : Covers 864066624 872455232 := covers_join cover864066624to868260928 cover868260928to872455232
private theorem cover872455232to880843840 : Covers 872455232 880843840 := covers_join cover872455232to876649536 cover876649536to880843840
private theorem cover880843840to889232448 : Covers 880843840 889232448 := covers_join cover880843840to885038144 cover885038144to889232448
private theorem cover889232448to897621056 : Covers 889232448 897621056 := covers_join cover889232448to893426752 cover893426752to897621056
private theorem cover897621056to906009664 : Covers 897621056 906009664 := covers_join cover897621056to901815360 cover901815360to906009664
private theorem cover906009664to914398272 : Covers 906009664 914398272 := covers_join cover906009664to910203968 cover910203968to914398272
private theorem cover914398272to922786880 : Covers 914398272 922786880 := covers_join cover914398272to918592576 cover918592576to922786880
private theorem cover922786880to931175488 : Covers 922786880 931175488 := covers_join cover922786880to926981184 cover926981184to931175488
private theorem cover931175488to939564096 : Covers 931175488 939564096 := covers_join cover931175488to935369792 cover935369792to939564096
private theorem cover939564096to947952704 : Covers 939564096 947952704 := covers_join cover939564096to943758400 cover943758400to947952704
private theorem cover947952704to956341312 : Covers 947952704 956341312 := covers_join cover947952704to952147008 cover952147008to956341312
private theorem cover956341312to964729920 : Covers 956341312 964729920 := covers_join cover956341312to960535616 cover960535616to964729920
private theorem cover964729920to973118528 : Covers 964729920 973118528 := covers_join cover964729920to968924224 cover968924224to973118528
private theorem cover973118528to981507136 : Covers 973118528 981507136 := covers_join cover973118528to977312832 cover977312832to981507136
private theorem cover981507136to989895744 : Covers 981507136 989895744 := covers_join cover981507136to985701440 cover985701440to989895744
private theorem cover989895744to998284352 : Covers 989895744 998284352 := covers_join cover989895744to994090048 cover994090048to998284352
private theorem cover40000to16817216 : Covers 40000 16817216 := covers_join cover40000to8428608 cover8428608to16817216
private theorem cover16817216to33594432 : Covers 16817216 33594432 := covers_join cover16817216to25205824 cover25205824to33594432
private theorem cover33594432to50371648 : Covers 33594432 50371648 := covers_join cover33594432to41983040 cover41983040to50371648
private theorem cover50371648to67148864 : Covers 50371648 67148864 := covers_join cover50371648to58760256 cover58760256to67148864
private theorem cover67148864to83926080 : Covers 67148864 83926080 := covers_join cover67148864to75537472 cover75537472to83926080
private theorem cover83926080to100703296 : Covers 83926080 100703296 := covers_join cover83926080to92314688 cover92314688to100703296
private theorem cover100703296to117480512 : Covers 100703296 117480512 := covers_join cover100703296to109091904 cover109091904to117480512
private theorem cover117480512to134257728 : Covers 117480512 134257728 := covers_join cover117480512to125869120 cover125869120to134257728
private theorem cover134257728to151034944 : Covers 134257728 151034944 := covers_join cover134257728to142646336 cover142646336to151034944
private theorem cover151034944to167812160 : Covers 151034944 167812160 := covers_join cover151034944to159423552 cover159423552to167812160
private theorem cover167812160to184589376 : Covers 167812160 184589376 := covers_join cover167812160to176200768 cover176200768to184589376
private theorem cover184589376to201366592 : Covers 184589376 201366592 := covers_join cover184589376to192977984 cover192977984to201366592
private theorem cover201366592to218143808 : Covers 201366592 218143808 := covers_join cover201366592to209755200 cover209755200to218143808
private theorem cover218143808to234921024 : Covers 218143808 234921024 := covers_join cover218143808to226532416 cover226532416to234921024
private theorem cover234921024to251698240 : Covers 234921024 251698240 := covers_join cover234921024to243309632 cover243309632to251698240
private theorem cover251698240to268475456 : Covers 251698240 268475456 := covers_join cover251698240to260086848 cover260086848to268475456
private theorem cover268475456to285252672 : Covers 268475456 285252672 := covers_join cover268475456to276864064 cover276864064to285252672
private theorem cover285252672to302029888 : Covers 285252672 302029888 := covers_join cover285252672to293641280 cover293641280to302029888
private theorem cover302029888to318807104 : Covers 302029888 318807104 := covers_join cover302029888to310418496 cover310418496to318807104
private theorem cover318807104to335584320 : Covers 318807104 335584320 := covers_join cover318807104to327195712 cover327195712to335584320
private theorem cover335584320to352361536 : Covers 335584320 352361536 := covers_join cover335584320to343972928 cover343972928to352361536
private theorem cover352361536to369138752 : Covers 352361536 369138752 := covers_join cover352361536to360750144 cover360750144to369138752
private theorem cover369138752to385915968 : Covers 369138752 385915968 := covers_join cover369138752to377527360 cover377527360to385915968
private theorem cover385915968to402693184 : Covers 385915968 402693184 := covers_join cover385915968to394304576 cover394304576to402693184
private theorem cover402693184to419470400 : Covers 402693184 419470400 := covers_join cover402693184to411081792 cover411081792to419470400
private theorem cover419470400to436247616 : Covers 419470400 436247616 := covers_join cover419470400to427859008 cover427859008to436247616
private theorem cover436247616to453024832 : Covers 436247616 453024832 := covers_join cover436247616to444636224 cover444636224to453024832
private theorem cover453024832to469802048 : Covers 453024832 469802048 := covers_join cover453024832to461413440 cover461413440to469802048
private theorem cover469802048to486579264 : Covers 469802048 486579264 := covers_join cover469802048to478190656 cover478190656to486579264
private theorem cover486579264to503356480 : Covers 486579264 503356480 := covers_join cover486579264to494967872 cover494967872to503356480
private theorem cover503356480to520133696 : Covers 503356480 520133696 := covers_join cover503356480to511745088 cover511745088to520133696
private theorem cover520133696to536910912 : Covers 520133696 536910912 := covers_join cover520133696to528522304 cover528522304to536910912
private theorem cover536910912to553688128 : Covers 536910912 553688128 := covers_join cover536910912to545299520 cover545299520to553688128
private theorem cover553688128to570465344 : Covers 553688128 570465344 := covers_join cover553688128to562076736 cover562076736to570465344
private theorem cover570465344to587242560 : Covers 570465344 587242560 := covers_join cover570465344to578853952 cover578853952to587242560
private theorem cover587242560to604019776 : Covers 587242560 604019776 := covers_join cover587242560to595631168 cover595631168to604019776
private theorem cover604019776to620796992 : Covers 604019776 620796992 := covers_join cover604019776to612408384 cover612408384to620796992
private theorem cover620796992to637574208 : Covers 620796992 637574208 := covers_join cover620796992to629185600 cover629185600to637574208
private theorem cover637574208to654351424 : Covers 637574208 654351424 := covers_join cover637574208to645962816 cover645962816to654351424
private theorem cover654351424to671128640 : Covers 654351424 671128640 := covers_join cover654351424to662740032 cover662740032to671128640
private theorem cover671128640to687905856 : Covers 671128640 687905856 := covers_join cover671128640to679517248 cover679517248to687905856
private theorem cover687905856to704683072 : Covers 687905856 704683072 := covers_join cover687905856to696294464 cover696294464to704683072
private theorem cover704683072to721460288 : Covers 704683072 721460288 := covers_join cover704683072to713071680 cover713071680to721460288
private theorem cover721460288to738237504 : Covers 721460288 738237504 := covers_join cover721460288to729848896 cover729848896to738237504
private theorem cover738237504to755014720 : Covers 738237504 755014720 := covers_join cover738237504to746626112 cover746626112to755014720
private theorem cover755014720to771791936 : Covers 755014720 771791936 := covers_join cover755014720to763403328 cover763403328to771791936
private theorem cover771791936to788569152 : Covers 771791936 788569152 := covers_join cover771791936to780180544 cover780180544to788569152
private theorem cover788569152to805346368 : Covers 788569152 805346368 := covers_join cover788569152to796957760 cover796957760to805346368
private theorem cover805346368to822123584 : Covers 805346368 822123584 := covers_join cover805346368to813734976 cover813734976to822123584
private theorem cover822123584to838900800 : Covers 822123584 838900800 := covers_join cover822123584to830512192 cover830512192to838900800
private theorem cover838900800to855678016 : Covers 838900800 855678016 := covers_join cover838900800to847289408 cover847289408to855678016
private theorem cover855678016to872455232 : Covers 855678016 872455232 := covers_join cover855678016to864066624 cover864066624to872455232
private theorem cover872455232to889232448 : Covers 872455232 889232448 := covers_join cover872455232to880843840 cover880843840to889232448
private theorem cover889232448to906009664 : Covers 889232448 906009664 := covers_join cover889232448to897621056 cover897621056to906009664
private theorem cover906009664to922786880 : Covers 906009664 922786880 := covers_join cover906009664to914398272 cover914398272to922786880
private theorem cover922786880to939564096 : Covers 922786880 939564096 := covers_join cover922786880to931175488 cover931175488to939564096
private theorem cover939564096to956341312 : Covers 939564096 956341312 := covers_join cover939564096to947952704 cover947952704to956341312
private theorem cover956341312to973118528 : Covers 956341312 973118528 := covers_join cover956341312to964729920 cover964729920to973118528
private theorem cover973118528to989895744 : Covers 973118528 989895744 := covers_join cover973118528to981507136 cover981507136to989895744
private theorem cover989895744to1000119360 : Covers 989895744 1000119360 := covers_join cover989895744to998284352 block476
private theorem cover40000to33594432 : Covers 40000 33594432 := covers_join cover40000to16817216 cover16817216to33594432
private theorem cover33594432to67148864 : Covers 33594432 67148864 := covers_join cover33594432to50371648 cover50371648to67148864
private theorem cover67148864to100703296 : Covers 67148864 100703296 := covers_join cover67148864to83926080 cover83926080to100703296
private theorem cover100703296to134257728 : Covers 100703296 134257728 := covers_join cover100703296to117480512 cover117480512to134257728
private theorem cover134257728to167812160 : Covers 134257728 167812160 := covers_join cover134257728to151034944 cover151034944to167812160
private theorem cover167812160to201366592 : Covers 167812160 201366592 := covers_join cover167812160to184589376 cover184589376to201366592
private theorem cover201366592to234921024 : Covers 201366592 234921024 := covers_join cover201366592to218143808 cover218143808to234921024
private theorem cover234921024to268475456 : Covers 234921024 268475456 := covers_join cover234921024to251698240 cover251698240to268475456
private theorem cover268475456to302029888 : Covers 268475456 302029888 := covers_join cover268475456to285252672 cover285252672to302029888
private theorem cover302029888to335584320 : Covers 302029888 335584320 := covers_join cover302029888to318807104 cover318807104to335584320
private theorem cover335584320to369138752 : Covers 335584320 369138752 := covers_join cover335584320to352361536 cover352361536to369138752
private theorem cover369138752to402693184 : Covers 369138752 402693184 := covers_join cover369138752to385915968 cover385915968to402693184
private theorem cover402693184to436247616 : Covers 402693184 436247616 := covers_join cover402693184to419470400 cover419470400to436247616
private theorem cover436247616to469802048 : Covers 436247616 469802048 := covers_join cover436247616to453024832 cover453024832to469802048
private theorem cover469802048to503356480 : Covers 469802048 503356480 := covers_join cover469802048to486579264 cover486579264to503356480
private theorem cover503356480to536910912 : Covers 503356480 536910912 := covers_join cover503356480to520133696 cover520133696to536910912
private theorem cover536910912to570465344 : Covers 536910912 570465344 := covers_join cover536910912to553688128 cover553688128to570465344
private theorem cover570465344to604019776 : Covers 570465344 604019776 := covers_join cover570465344to587242560 cover587242560to604019776
private theorem cover604019776to637574208 : Covers 604019776 637574208 := covers_join cover604019776to620796992 cover620796992to637574208
private theorem cover637574208to671128640 : Covers 637574208 671128640 := covers_join cover637574208to654351424 cover654351424to671128640
private theorem cover671128640to704683072 : Covers 671128640 704683072 := covers_join cover671128640to687905856 cover687905856to704683072
private theorem cover704683072to738237504 : Covers 704683072 738237504 := covers_join cover704683072to721460288 cover721460288to738237504
private theorem cover738237504to771791936 : Covers 738237504 771791936 := covers_join cover738237504to755014720 cover755014720to771791936
private theorem cover771791936to805346368 : Covers 771791936 805346368 := covers_join cover771791936to788569152 cover788569152to805346368
private theorem cover805346368to838900800 : Covers 805346368 838900800 := covers_join cover805346368to822123584 cover822123584to838900800
private theorem cover838900800to872455232 : Covers 838900800 872455232 := covers_join cover838900800to855678016 cover855678016to872455232
private theorem cover872455232to906009664 : Covers 872455232 906009664 := covers_join cover872455232to889232448 cover889232448to906009664
private theorem cover906009664to939564096 : Covers 906009664 939564096 := covers_join cover906009664to922786880 cover922786880to939564096
private theorem cover939564096to973118528 : Covers 939564096 973118528 := covers_join cover939564096to956341312 cover956341312to973118528
private theorem cover973118528to1000119360 : Covers 973118528 1000119360 := covers_join cover973118528to989895744 cover989895744to1000119360
private theorem cover40000to67148864 : Covers 40000 67148864 := covers_join cover40000to33594432 cover33594432to67148864
private theorem cover67148864to134257728 : Covers 67148864 134257728 := covers_join cover67148864to100703296 cover100703296to134257728
private theorem cover134257728to201366592 : Covers 134257728 201366592 := covers_join cover134257728to167812160 cover167812160to201366592
private theorem cover201366592to268475456 : Covers 201366592 268475456 := covers_join cover201366592to234921024 cover234921024to268475456
private theorem cover268475456to335584320 : Covers 268475456 335584320 := covers_join cover268475456to302029888 cover302029888to335584320
private theorem cover335584320to402693184 : Covers 335584320 402693184 := covers_join cover335584320to369138752 cover369138752to402693184
private theorem cover402693184to469802048 : Covers 402693184 469802048 := covers_join cover402693184to436247616 cover436247616to469802048
private theorem cover469802048to536910912 : Covers 469802048 536910912 := covers_join cover469802048to503356480 cover503356480to536910912
private theorem cover536910912to604019776 : Covers 536910912 604019776 := covers_join cover536910912to570465344 cover570465344to604019776
private theorem cover604019776to671128640 : Covers 604019776 671128640 := covers_join cover604019776to637574208 cover637574208to671128640
private theorem cover671128640to738237504 : Covers 671128640 738237504 := covers_join cover671128640to704683072 cover704683072to738237504
private theorem cover738237504to805346368 : Covers 738237504 805346368 := covers_join cover738237504to771791936 cover771791936to805346368
private theorem cover805346368to872455232 : Covers 805346368 872455232 := covers_join cover805346368to838900800 cover838900800to872455232
private theorem cover872455232to939564096 : Covers 872455232 939564096 := covers_join cover872455232to906009664 cover906009664to939564096
private theorem cover939564096to1000119360 : Covers 939564096 1000119360 := covers_join cover939564096to973118528 cover973118528to1000119360
private theorem cover40000to134257728 : Covers 40000 134257728 := covers_join cover40000to67148864 cover67148864to134257728
private theorem cover134257728to268475456 : Covers 134257728 268475456 := covers_join cover134257728to201366592 cover201366592to268475456
private theorem cover268475456to402693184 : Covers 268475456 402693184 := covers_join cover268475456to335584320 cover335584320to402693184
private theorem cover402693184to536910912 : Covers 402693184 536910912 := covers_join cover402693184to469802048 cover469802048to536910912
private theorem cover536910912to671128640 : Covers 536910912 671128640 := covers_join cover536910912to604019776 cover604019776to671128640
private theorem cover671128640to805346368 : Covers 671128640 805346368 := covers_join cover671128640to738237504 cover738237504to805346368
private theorem cover805346368to939564096 : Covers 805346368 939564096 := covers_join cover805346368to872455232 cover872455232to939564096
private theorem cover40000to268475456 : Covers 40000 268475456 := covers_join cover40000to134257728 cover134257728to268475456
private theorem cover268475456to536910912 : Covers 268475456 536910912 := covers_join cover268475456to402693184 cover402693184to536910912
private theorem cover536910912to805346368 : Covers 536910912 805346368 := covers_join cover536910912to671128640 cover671128640to805346368
private theorem cover805346368to1000119360 : Covers 805346368 1000119360 := covers_join cover805346368to939564096 cover939564096to1000119360
private theorem cover40000to536910912 : Covers 40000 536910912 := covers_join cover40000to268475456 cover268475456to536910912
private theorem cover536910912to1000119360 : Covers 536910912 1000119360 := covers_join cover536910912to805346368 cover805346368to1000119360
private theorem cover40000to1000119360 : Covers 40000 1000119360 := covers_join cover40000to536910912 cover536910912to1000119360

end SevenDigits

theorem OMA.solution : OMA.R_oeis_a131615_R1.H1 := by
  intro k lo hi
  exact SevenDigits.cover40000to1000119360 k lo (by omega)
