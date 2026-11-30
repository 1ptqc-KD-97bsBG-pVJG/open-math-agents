import OMAReductions.R_oeis_a131617_R1

-- Credit: @1ptqc-KD-97bsBG-pVJG
/-! # Checking for a decimal five in powers of three

Adapted from the decimal-nine verifier for OEIS A131613.R1.H1
(https://github.com/lefttosolve2/open-math-agents/pull/142552).
This version checks for a five by requiring bits zero and two and excluding bit
one, which rules out seven. The same mask is used in the proof and in the sweep.

Each lane packs the trailing decimal digits of one power into four-bit fields.
The sweep advances even and odd exponents from separate seeds, multiplying by
nine at each step. For a digit `d` and incoming carry `c` between zero and eight,
`(15*d+c)/16` and `(9*d+c)/10` give the same quotient. Correcting the low
nibble gives the decimal remainder, and a guard nibble separates adjacent lanes.
The guard records whether at least one digit in its lane is five.
-/

namespace FiveDigits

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

def hits (u x : ℕ) : ℕ := (x &&& (x>>>2)) &&& (u ^^^ ((x>>>1) &&& u))

def marks : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => 16*marks d (x/10)+(if x%10=5 then 1 else 0)

theorem hits_cons (u A b : ℕ) (hb : b<10) :
    hits (16*u+1) (16*A+b) = 16*hits u A + if b=5 then 1 else 0 := by
  let x := 16*A+b
  let v := 16*u+1
  have x4 : x>>>4=A := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have v4 : v>>>4=u := by rw [Nat.shiftRight_eq_div_pow]; dsimp [v]; omega
  have shift (s : ℕ) : (x>>>s)>>>4=A>>>s := by
    rw [←x4, ←Nat.shiftRight_add, ←Nat.shiftRight_add, Nat.add_comm s 4]
  have hi : hits v x / 16 = hits u A := by
    change hits v x / 2^4 = _
    rw [←Nat.shiftRight_eq_div_pow]
    simp only [hits, Nat.shiftRight_and_distrib, Nat.shiftRight_xor_distrib, x4, v4, shift]
  have low : hits v x % 16 = if b=5 then 1 else 0 := by
    dsimp only [hits, v]
    rw [Nat.and_xor_distrib_left, ←Nat.and_assoc, split_and, split_and]
    change (_ ^^^ _) % 2^4 = _
    rw [Nat.xor_mod_two_pow]
    have peel (n w : ℕ) (hw : w<2) : (16*n+w)%2^4=w := by omega
    rw [peel _ _ (Nat.mod_lt _ (by decide)), peel _ _ (Nat.mod_lt _ (by decide))]
    change ((_ &&& _) % 2^1 ^^^ (_ &&& _) % 2^1) = _
    simp only [Nat.and_mod_two_pow]
    change ((x%2 &&& (x>>>2)%2) ^^^ ((x%2 &&& (x>>>2)%2) &&& (x>>>1)%2)) = _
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
    ∃ j<d, a/10^j%10=5 := by
  induction d generalizing a with
  | zero => contradiction
  | succ d ih =>
    by_cases z : a%10=5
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
    ∃ j<d, a/10^j%10=5 := by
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
    ∀ p ∈ t, ∃ j<p.1, p.2/10^j%10=5 := by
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

def vtest5 (start W T codes : ℕ) : Bool :=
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
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (9^l*p.2)/10^j%10=5 := by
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

theorem vtest5_sound (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest5 a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*(2*T)) :
    ∃ j, (3^k)/10^j%10=5 := by
  simp only [vtest5,forceN_eq,modular_spec _ _ _ _ ht,modular_spec _ _ _ _ ha,seed9_spec] at pass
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
  change 9^(r/2)*3^(a+q*(2*T)+r%2)/10^j%10=5 at dig
  rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_add,eqn] at dig
  exact ⟨j,dig⟩

private lemma nd (j : ℕ) : ∀ x : ℕ, 5 ∉ Nat.digits 10 x → x / 10 ^ j % 10 ≠ 5 := by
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
  ∀ k : ℕ, lo ≤ k → k < hi → 5 ∈ Nat.digits 10 (3^k)

theorem covers_five (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest5 a W T c=true) : Covers a (a+W*(2*T)) := by
  intro k l h
  obtain ⟨j,v⟩ := vtest5_sound a W T c ha ht pass l h
  by_contra miss
  exact nd j _ miss v

theorem covers_join {a b c : ℕ} (left : Covers a b) (right : Covers b c) : Covers a c := by
  intro k lo hi
  by_cases h : k<b
  · exact left k lo h
  · exact right k (by omega) hi

end FiveDigits

namespace FiveDigits

/- Each hexadecimal nibble selects 60 + 12*d decimal places for one pair of lanes.
The kernel checks the resulting precision at every exponent in the interval. -/

private def precision0 : ℕ := 0x3332633543341332533345343324476434544453234442343433723333343234343343433324342532444432253225234333323223342333633343323335433535343426344333436232333353233242423243343333332343333442734333433323543233223243224333233233234323343343532232235232433242322334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass0 : PLift (vtest5 40000 256 4096 precision0 = true) := ⟨by decide +kernel⟩
private theorem block0 : Covers 40000 2137152 :=
  covers_five 40000 256 4096 precision0 (by decide) (by decide) pass0.down

private def precision1 : ℕ := 0x2443332422337253442624334425534645332442332433322322342422433337342344733364332422453136233363333343252332642533343232435326333633642453325462243352324542352423223533342336643324334536363242463442243342565323533233355332433832223534332633232323453233253324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass1 : PLift (vtest5 2137152 256 4096 precision1 = true) := ⟨by decide +kernel⟩
private theorem block1 : Covers 2137152 4234304 :=
  covers_five 2137152 256 4096 precision1 (by decide) (by decide) pass1.down

private def precision2 : ℕ := 0x3344547423343444223353424233343334323339232422323533542432522245243333343343335233234424343335333232533334323244342439434344652234442233334234323547333234353644333543243335233235323337434523334542324325322238435333343343432343424353223333434323543333346323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass2 : PLift (vtest5 4234304 256 4096 precision2 = true) := ⟨by decide +kernel⟩
private theorem block2 : Covers 4234304 6331456 :=
  covers_five 4234304 256 4096 precision2 (by decide) (by decide) pass2.down

private def precision3 : ℕ := 0x2333222344334434453432523733333243353332334353323446334233324443445634432243525244223244232323333254224423334243243223242335433333533332653233233344545237523433353442424334542433223323323313226324634424252454453312347232433333364325322433322424343353423335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass3 : PLift (vtest5 6331456 256 4096 precision3 = true) := ⟨by decide +kernel⟩
private theorem block3 : Covers 6331456 8428608 :=
  covers_five 6331456 256 4096 precision3 (by decide) (by decide) pass3.down

private def precision4 : ℕ := 0x4245322242363452444332334333333433252343433424454343334344333352433344353243324224344324244a46423435333333524533252534334525235323342424334246523424433353243343322242232435423346343324443433522233354432733323243353463322332432344423562423534565463332343335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass4 : PLift (vtest5 8428608 256 4096 precision4 = true) := ⟨by decide +kernel⟩
private theorem block4 : Covers 8428608 10525760 :=
  covers_five 8428608 256 4096 precision4 (by decide) (by decide) pass4.down

private def precision5 : ℕ := 0x4454563744533443343333244353333332233343424442233834334344354332333343324552423323333535234232334432332262223443424443434332235233323542422333343433363323534323433563222435233235332355443435243522333633453553352326632233223242343243444435422343244324333336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass5 : PLift (vtest5 10525760 256 4096 precision5 = true) := ⟨by decide +kernel⟩
private theorem block5 : Covers 10525760 12622912 :=
  covers_five 10525760 256 4096 precision5 (by decide) (by decide) pass5.down

private def precision6 : ℕ := 0x3334533433432522243223313243322333333634222413324322343433364342363432324252265433434233433346323413423222323344342343442343343322254335333343362325325354452232343134432243233334332333234424432264463453a53433322326522334343434232422342234434323233444374333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass6 : PLift (vtest5 12622912 256 4096 precision6 = true) := ⟨by decide +kernel⟩
private theorem block6 : Covers 12622912 14720064 :=
  covers_five 12622912 256 4096 precision6 (by decide) (by decide) pass6.down

private def precision7 : ℕ := 0x3345343343373533323324434346343442335337442244522354263333352335232443333433344323434443345442334223432264322632634536274454222433228323233332333213343223343735433423434323423354233233333425337634433423224433534323253233335232243323223334333352242433333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass7 : PLift (vtest5 14720064 256 4096 precision7 = true) := ⟨by decide +kernel⟩
private theorem block7 : Covers 14720064 16817216 :=
  covers_five 14720064 256 4096 precision7 (by decide) (by decide) pass7.down

private def precision8 : ℕ := 0x2342233332444233333232233554345443223444354534352324453553332346243233533543463315232445242743433322433343522324324246323332373233423633333424223224332252433442333234335324432332543432243644423243423535343333544533444249333224223333544423223646223333553342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass8 : PLift (vtest5 16817216 256 4096 precision8 = true) := ⟨by decide +kernel⟩
private theorem block8 : Covers 16817216 18914368 :=
  covers_five 16817216 256 4096 precision8 (by decide) (by decide) pass8.down

private def precision9 : ℕ := 0x4454234232343433222224432445324332423335323342233433332443534333343523334325322443223642354543636333334342542132333235344243453364343533325443323322222242326245243223344442433344443534353353333434323233223442233343332334223333233343443333643222223434434344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass9 : PLift (vtest5 18914368 256 4096 precision9 = true) := ⟨by decide +kernel⟩
private theorem block9 : Covers 18914368 21011520 :=
  covers_five 18914368 256 4096 precision9 (by decide) (by decide) pass9.down

private def precision10 : ℕ := 0x3241333433353333533234325233354333334332733334433444234243243324233532324532434342435334434343333332332342532333344343363344234644233433483332353354263335343443244342432343334333343434233353344252323325534434343421243332233342334333433235233323442322334322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass10 : PLift (vtest5 21011520 256 4096 precision10 = true) := ⟨by decide +kernel⟩
private theorem block10 : Covers 21011520 23108672 :=
  covers_five 21011520 256 4096 precision10 (by decide) (by decide) pass10.down

private def precision11 : ℕ := 0x3333333234224464354442443223234363523332225322383322434233533443244433353235322533234223364334443343322235273454345243332342425443233333332243335563323433344353232343533234332223324233475352342346333254323322334433363233553333433434243225333336233324324533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass11 : PLift (vtest5 23108672 256 4096 precision11 = true) := ⟨by decide +kernel⟩
private theorem block11 : Covers 23108672 25205824 :=
  covers_five 23108672 256 4096 precision11 (by decide) (by decide) pass11.down

private def precision12 : ℕ := 0x4344333323323422234332332344443332544434123333454332345647333226354243372334343232423752224333442343323433232534233224422233332235335233334353434435533432426533543232332322434354236343433324442244425326645313334334243446233334621325452334344322353363443325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass12 : PLift (vtest5 25205824 256 4096 precision12 = true) := ⟨by decide +kernel⟩
private theorem block12 : Covers 25205824 27302976 :=
  covers_five 25205824 256 4096 precision12 (by decide) (by decide) pass12.down

private def precision13 : ℕ := 0x3352322222324243232334433333465232322433226333334243633432423353432322334244423235425342224233133343523323732242332323343323432336343363322333343542243443322335232242332454332233223262424432344334222343736333433423345222233233333435323334322323323464453333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass13 : PLift (vtest5 27302976 256 4096 precision13 = true) := ⟨by decide +kernel⟩
private theorem block13 : Covers 27302976 29400128 :=
  covers_five 27302976 256 4096 precision13 (by decide) (by decide) pass13.down

private def precision14 : ℕ := 0x4223363345223635332444222233332323452423232333433323254345343445444243242334824343353333243544322263333533222435324222334324333423432442334334432441333333422333333642343346533444463232432444234333424233333255333334233243532375356443323443322232334332232524
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass14 : PLift (vtest5 29400128 256 4096 precision14 = true) := ⟨by decide +kernel⟩
private theorem block14 : Covers 29400128 31497280 :=
  covers_five 29400128 256 4096 precision14 (by decide) (by decide) pass14.down

private def precision15 : ℕ := 0x2324242423534333326222235424233433536332223333533634343433332365343343533433423433344434443334332354344443224244234333235423342333323354244354332343342424324326323433422433333433433364242244343524232223433255334332332233244233444352343234232233322643322333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass15 : PLift (vtest5 31497280 256 4096 precision15 = true) := ⟨by decide +kernel⟩
private theorem block15 : Covers 31497280 33594432 :=
  covers_five 31497280 256 4096 precision15 (by decide) (by decide) pass15.down

private def precision16 : ℕ := 0x1323333343334335454225342323234243334443243333322353543342653624345344332423423223344433324243442424443353332432332414433334335433322323333332335233524342337334344333544232463333645313363423633245433433532453443433443363322433433244342323323222243332443344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass16 : PLift (vtest5 33594432 256 4096 precision16 = true) := ⟨by decide +kernel⟩
private theorem block16 : Covers 33594432 35691584 :=
  covers_five 33594432 256 4096 precision16 (by decide) (by decide) pass16.down

private def precision17 : ℕ := 0x2322344233343225343342423334543633323543524263322322354223343432424335333245233433464332336333344332243222342334346232333444355333834344335444442454323332323344333333232752542333333323723243534252242732323643223324233334333334435323424244322422352422344323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass17 : PLift (vtest5 35691584 256 4096 precision17 = true) := ⟨by decide +kernel⟩
private theorem block17 : Covers 35691584 37788736 :=
  covers_five 35691584 256 4096 precision17 (by decide) (by decide) pass17.down

private def precision18 : ℕ := 0x2325623533254434342333533453334623344353433343225244332244453332233334533423426333324323342226343324343344423255334234242334344354322334443524325323333462332322444332322524322523334443335343633451542446433433553444443323475344345544322433535343433532332433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass18 : PLift (vtest5 37788736 256 4096 precision18 = true) := ⟨by decide +kernel⟩
private theorem block18 : Covers 37788736 39885888 :=
  covers_five 37788736 256 4096 precision18 (by decide) (by decide) pass18.down

private def precision19 : ℕ := 0x6645332354349233333333222332444343232623434353544353744432532342244323542233325373233435323334224443442443233335424322332343323323222333434542334224522334232253243252341332333233245433233232313334233332464324353342423393224343233233424424322335523333344253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass19 : PLift (vtest5 39885888 256 4096 precision19 = true) := ⟨by decide +kernel⟩
private theorem block19 : Covers 39885888 41983040 :=
  covers_five 39885888 256 4096 precision19 (by decide) (by decide) pass19.down

private def precision20 : ℕ := 0x3236433323237332242233434453225353332222343332523233332433455324334232433233452453243213444324324332442343254524435642423232433434763334333233432324324283545323524252333343432282433622332235444333425243334233253354334423343333442533433343243233437343333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass20 : PLift (vtest5 41983040 256 4096 precision20 = true) := ⟨by decide +kernel⟩
private theorem block20 : Covers 41983040 44080192 :=
  covers_five 41983040 256 4096 precision20 (by decide) (by decide) pass20.down

private def precision21 : ℕ := 0x3434244323233333343324225334432434434253225333332443235432333532432442351336423522224344223222242433333323253314223333327233233533333433443335325332343322233524333653334353143633533323352352653323244435355332234333233324353343442323532434512363333442244223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass21 : PLift (vtest5 44080192 256 4096 precision21 = true) := ⟨by decide +kernel⟩
private theorem block21 : Covers 44080192 46177344 :=
  covers_five 44080192 256 4096 precision21 (by decide) (by decide) pass21.down

private def precision22 : ℕ := 0x5335233345433234244563343323424222443422322353133424323322423222214433334545343324543342633436323233343323444252322356342324332432434445353234463234222253222332442343334633563443244334534333532235423242234443144432243344333253341454242344344254223443233443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass22 : PLift (vtest5 46177344 256 4096 precision22 = true) := ⟨by decide +kernel⟩
private theorem block22 : Covers 46177344 48274496 :=
  covers_five 46177344 256 4096 precision22 (by decide) (by decide) pass22.down

private def precision23 : ℕ := 0x2243462332324223325333326332335643223443242324433354434434262324224223354333132473224243234233433334534333333442433332332343334326351344634432332343324433333332252444494343224523554423434355334435222223233353342233444333423423324335533533325142263333227242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass23 : PLift (vtest5 48274496 256 4096 precision23 = true) := ⟨by decide +kernel⟩
private theorem block23 : Covers 48274496 50371648 :=
  covers_five 48274496 256 4096 precision23 (by decide) (by decide) pass23.down

private def precision24 : ℕ := 0x3334423333333433244335332536334342232433233343324233343554433233133533623333234332244232353424323223332444336733334422262333444432333423243425333234333452342433353223232523233353223444274532243322234134342344332444324244323442332323333233234444122322332325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass24 : PLift (vtest5 50371648 256 4096 precision24 = true) := ⟨by decide +kernel⟩
private theorem block24 : Covers 50371648 52468800 :=
  covers_five 50371648 256 4096 precision24 (by decide) (by decide) pass24.down

private def precision25 : ℕ := 0x4334324632433434462133222435234323445233552422334464223223333332333535342223343234333423333434233532334354333655444443323452432232443532544333345532254334532433233333634432325373243342334353243422345325225433343234443324355222353333422223342234332333333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass25 : PLift (vtest5 52468800 256 4096 precision25 = true) := ⟨by decide +kernel⟩
private theorem block25 : Covers 52468800 54565952 :=
  covers_five 52468800 256 4096 precision25 (by decide) (by decide) pass25.down

private def precision26 : ℕ := 0x2443233443422322358432342235333343243344435233243253243213623324233425143243353335332333522223537454543453232333364323326524433253332442322533233423122523333223343344523232333443533443432442323634333334365424233224433736523222343252532354333232423333534353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass26 : PLift (vtest5 54565952 256 4096 precision26 = true) := ⟨by decide +kernel⟩
private theorem block26 : Covers 54565952 56663104 :=
  covers_five 54565952 256 4096 precision26 (by decide) (by decide) pass26.down

private def precision27 : ℕ := 0x2344413425532233353442235232332442434422223337353431443352335233333423434323332223332543333444423433523442343224353233343533323354336433463324342323232243223365223343343354453233332443243336244323232233244244232323333343323344444323335334333523245322424243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass27 : PLift (vtest5 56663104 256 4096 precision27 = true) := ⟨by decide +kernel⟩
private theorem block27 : Covers 56663104 58760256 :=
  covers_five 56663104 256 4096 precision27 (by decide) (by decide) pass27.down

private def precision28 : ℕ := 0x3443332332352322333253335365344242543237754733432333435332332234332333334333433433425334615334444123322344523433542233334433334333343742335263234234354234532333353332334334322444433333343364143333222343332234362443333232343232532344336434632632243233423552
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass28 : PLift (vtest5 58760256 256 4096 precision28 = true) := ⟨by decide +kernel⟩
private theorem block28 : Covers 58760256 60857408 :=
  covers_five 58760256 256 4096 precision28 (by decide) (by decide) pass28.down

private def precision29 : ℕ := 0x3335343434133453344383247334433334635333323243542442244333333423232244334334425244332332332343335233442443434453342323634443652432234343542452353264552325323332434322222324232323462343653233373333234122333244423454445233334342344363233433333351435233242432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass29 : PLift (vtest5 60857408 256 4096 precision29 = true) := ⟨by decide +kernel⟩
private theorem block29 : Covers 60857408 62954560 :=
  covers_five 60857408 256 4096 precision29 (by decide) (by decide) pass29.down

private def precision30 : ℕ := 0x2343343232342333423336234443233644333355342444346442242242445224234214434323333343134374235343232354424323224353422343242252522236252333622443442533334323332534224564332243352335334443434433464236222333333632233245322226423332332332333434422343245323323332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass30 : PLift (vtest5 62954560 256 4096 precision30 = true) := ⟨by decide +kernel⟩
private theorem block30 : Covers 62954560 65051712 :=
  covers_five 62954560 256 4096 precision30 (by decide) (by decide) pass30.down

private def precision31 : ℕ := 0x5433442235348332323344335322445243245332329244244323424333244243354432335433243333333532443223233454433324344333234243232443443333332333233224322344322323253423235334323324432534344353223232433433334434444323332225232325333454223334223243334354332325552443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass31 : PLift (vtest5 65051712 256 4096 precision31 = true) := ⟨by decide +kernel⟩
private theorem block31 : Covers 65051712 67148864 :=
  covers_five 65051712 256 4096 precision31 (by decide) (by decide) pass31.down

private def precision32 : ℕ := 0x2333333355332344324443333332234232422223343322332223343322323725243363333332432332424235323243233552342544223234425442533455442322333234333334323433233633324333232224233445513222225323242343433435424342434332424433243533233655335334235323333333443324333322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass32 : PLift (vtest5 67148864 256 4096 precision32 = true) := ⟨by decide +kernel⟩
private theorem block32 : Covers 67148864 69246016 :=
  covers_five 67148864 256 4096 precision32 (by decide) (by decide) pass32.down

private def precision33 : ℕ := 0x3243524423313423343446333432232443523424342253435434433233753433223323233334344325543322523422224434383223454334334335333335353324543426353323234223333434343223444433423363533424234423433542325333342533523353322344421434334253343425323433333433332343323332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass33 : PLift (vtest5 69246016 256 4096 precision33 = true) := ⟨by decide +kernel⟩
private theorem block33 : Covers 69246016 71343168 :=
  covers_five 69246016 256 4096 precision33 (by decide) (by decide) pass33.down

private def precision34 : ℕ := 0x3242453524223354342323432532424332223233234542532453224442333222333343254544425343362433436232313344233443324334444332443454443342533342453325235633233333332335343232324333334334552233423334562233342434333242222233332235334445433232443335233223434333222322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass34 : PLift (vtest5 71343168 256 4096 precision34 = true) := ⟨by decide +kernel⟩
private theorem block34 : Covers 71343168 73440320 :=
  covers_five 71343168 256 4096 precision34 (by decide) (by decide) pass34.down

private def precision35 : ℕ := 0x3232224332336553463254262833342332364233426233445343323352344533333352333323224333232623433423533333332433924543433332463333543244723332342226222216233332322333333333324535253563243334234234343335333244444334334233225444223334232343333344522532453444342433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass35 : PLift (vtest5 73440320 256 4096 precision35 = true) := ⟨by decide +kernel⟩
private theorem block35 : Covers 73440320 75537472 :=
  covers_five 73440320 256 4096 precision35 (by decide) (by decide) pass35.down

private def precision36 : ℕ := 0x3332323323233233234433332535232833533233432333233243355743324523532444434423334455433533333434433334333352223342443434554424337223425233343425532343323433325433324423333443334434532333244244324433334424343234233833544444233443632533333624322243333432332242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass36 : PLift (vtest5 75537472 256 4096 precision36 = true) := ⟨by decide +kernel⟩
private theorem block36 : Covers 75537472 77634624 :=
  covers_five 75537472 256 4096 precision36 (by decide) (by decide) pass36.down

private def precision37 : ℕ := 0x2323344233433332327432322334333453323443225646354422532352244332242354453433322244524223232333354442563325334243333553343333243333533355454333334234223332333333232435222233362445443332433333223442244634453432234433363323335323423334423323224233333253455246
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass37 : PLift (vtest5 77634624 256 4096 precision37 = true) := ⟨by decide +kernel⟩
private theorem block37 : Covers 77634624 79731776 :=
  covers_five 77634624 256 4096 precision37 (by decide) (by decide) pass37.down

private def precision38 : ℕ := 0x3533322434554633344352343322245433353335333333454225232322342343243342434334433333364423534235233344423324343336532234324743343245333453433352344352334123752324342324533453434433342423432332323735261443336443635344127324344324423424343545432333433334333643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass38 : PLift (vtest5 79731776 256 4096 precision38 = true) := ⟨by decide +kernel⟩
private theorem block38 : Covers 79731776 81828928 :=
  covers_five 79731776 256 4096 precision38 (by decide) (by decide) pass38.down

private def precision39 : ℕ := 0x4323533423222424233434334422333243533234432235423332372733633335332352343433633234322354222323323734132533243122434324333354442433233243434344334443234523332423357424343554233234243372323342342436322433454233334443343244542433333324434352124363343334333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass39 : PLift (vtest5 81828928 256 4096 precision39 = true) := ⟨by decide +kernel⟩
private theorem block39 : Covers 81828928 83926080 :=
  covers_five 81828928 256 4096 precision39 (by decide) (by decide) pass39.down

private def precision40 : ℕ := 0x2364424443334242432422323383343432333343333233133234233345334323222432233343433224333242244323334446233333423443254543534333443363242334533352324322434543323532322463352232322235543244633443532222524547242223534233433223543332324333234334335332245223243233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass40 : PLift (vtest5 83926080 256 4096 precision40 = true) := ⟨by decide +kernel⟩
private theorem block40 : Covers 83926080 86023232 :=
  covers_five 83926080 256 4096 precision40 (by decide) (by decide) pass40.down

private def precision41 : ℕ := 0x2242223343242443543332343354233342233234434252333242435332372344353435322434233544423433534422322234223323334344422246423233333343423255234232343323332422333333322342543343343324332355422333532334373333833322326233444333263342252323354224332342264232333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass41 : PLift (vtest5 86023232 256 4096 precision41 = true) := ⟨by decide +kernel⟩
private theorem block41 : Covers 86023232 88120384 :=
  covers_five 86023232 256 4096 precision41 (by decide) (by decide) pass41.down

private def precision42 : ℕ := 0x3223332422224335343273543353332343332333332334333443324533333334374233233236222542356362234223243333322335323333625443325353433242343244254224233362323242623433234322343235224833324433246432534443333232222334443332444423463553255343345333623322434523332334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass42 : PLift (vtest5 88120384 256 4096 precision42 = true) := ⟨by decide +kernel⟩
private theorem block42 : Covers 88120384 90217536 :=
  covers_five 88120384 256 4096 precision42 (by decide) (by decide) pass42.down

private def precision43 : ℕ := 0x4232332242332543355223333443533342425234322423243224433332223332343264444333543235332333434324343343432343424254555325233332533333345433524222449333352232245332343336233245424323434252324634234433233334523444332342443434433454433631323441425443342542242334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass43 : PLift (vtest5 90217536 256 4096 precision43 = true) := ⟨by decide +kernel⟩
private theorem block43 : Covers 90217536 92314688 :=
  covers_five 90217536 256 4096 precision43 (by decide) (by decide) pass43.down

private def precision44 : ℕ := 0x3443333353433334333333338242332423422332633224332433364234322455324344432342534234833244343244435432334443354233242232423824233342332433233244243543335334632343324523333332434245443423236334532332422322425432332733332452332532223327344212232234242332444232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass44 : PLift (vtest5 92314688 256 4096 precision44 = true) := ⟨by decide +kernel⟩
private theorem block44 : Covers 92314688 94411840 :=
  covers_five 92314688 256 4096 precision44 (by decide) (by decide) pass44.down

private def precision45 : ℕ := 0x3434333324253324334334335323334232323424324442235232423434424433234343423442523422333525235332354234363222243334242343344323324425433342634434352244322534532344343324332324253335342535335333323342246243323432354472343432344333435336233334353342423326545232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass45 : PLift (vtest5 94411840 256 4096 precision45 = true) := ⟨by decide +kernel⟩
private theorem block45 : Covers 94411840 96508992 :=
  covers_five 94411840 256 4096 precision45 (by decide) (by decide) pass45.down

private def precision46 : ℕ := 0x3333455335344343232324323323334324222353454327333333344234424528332333436433422333324244442234234443433453344424243422424434435343233234423234436233237326332433243622423233334532435253223323343444452332435333433353525344244141444324443533232443458244224363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass46 : PLift (vtest5 96508992 256 4096 precision46 = true) := ⟨by decide +kernel⟩
private theorem block46 : Covers 96508992 98606144 :=
  covers_five 96508992 256 4096 precision46 (by decide) (by decide) pass46.down

private def precision47 : ℕ := 0x2353433353224343655213246434543223333333335223363332325356435346433622333323273424645424232232234323245543243323354423473333423243434444242343543323553443632533334673532332243243322225354232542334332532533324344435433134523362334826534343333334253422343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass47 : PLift (vtest5 98606144 256 4096 precision47 = true) := ⟨by decide +kernel⟩
private theorem block47 : Covers 98606144 100703296 :=
  covers_five 98606144 256 4096 precision47 (by decide) (by decide) pass47.down

private def precision48 : ℕ := 0x4234333363133323542334343344334343533444333433344436533434244333344235439643333223443344323224523354343234435334372243322334223334232243363633342344233752335333343432225435353454544213333343223332533334433433555433432344344343255353434536232343434437373232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass48 : PLift (vtest5 100703296 256 4096 precision48 = true) := ⟨by decide +kernel⟩
private theorem block48 : Covers 100703296 102800448 :=
  covers_five 100703296 256 4096 precision48 (by decide) (by decide) pass48.down

private def precision49 : ℕ := 0x3433333334532333334534324435244233424533333232443333234233433423443464333424312346232233346322332243433432354334643443433365228463682234325565242335432354332234332254434345353332234233243542353542352243452325234463122545343282226342432244334523323132464544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass49 : PLift (vtest5 102800448 256 4096 precision49 = true) := ⟨by decide +kernel⟩
private theorem block49 : Covers 102800448 104897600 :=
  covers_five 102800448 256 4096 precision49 (by decide) (by decide) pass49.down

private def precision50 : ℕ := 0x2463422373232323343223243423434263433424335423334432632323435433222455332352233433323545242323321233242236434432443432334236522344444333454632344433334524535243343423324233434432523233255442363343225323433333243233353633434523232333332334332333433223232232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass50 : PLift (vtest5 104897600 256 4096 precision50 = true) := ⟨by decide +kernel⟩
private theorem block50 : Covers 104897600 106994752 :=
  covers_five 104897600 256 4096 precision50 (by decide) (by decide) pass50.down

private def precision51 : ℕ := 0x6424525332223344344233432231623523633423334426234333443532234334433322433243544334524334233233263333463333634332442432245523422433562454322434433453425334432333434421223443344243423423333435425443452334234443232544333234322223446322433432333333432322532363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass51 : PLift (vtest5 106994752 256 4096 precision51 = true) := ⟨by decide +kernel⟩
private theorem block51 : Covers 106994752 109091904 :=
  covers_five 106994752 256 4096 precision51 (by decide) (by decide) pass51.down

private def precision52 : ℕ := 0x2223333232423233232224333334323343274442532535343443333353233243233434233353434424313315324234443226324342354453343233435426535233335333333333634333423232534323623254313344433345352323344224253233333532235325332322344343532332244432433223224323335223324235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass52 : PLift (vtest5 109091904 256 4096 precision52 = true) := ⟨by decide +kernel⟩
private theorem block52 : Covers 109091904 111189056 :=
  covers_five 109091904 256 4096 precision52 (by decide) (by decide) pass52.down

private def precision53 : ℕ := 0x3333334242224533343242543434343322334333624222432253244332544224333322223232431433233333233334644346432333428333235344323432223342332333433333323243272335232322432343335532533222434237442343435234333433344323244432463242542243234422254243423243555223434224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass53 : PLift (vtest5 111189056 256 4096 precision53 = true) := ⟨by decide +kernel⟩
private theorem block53 : Covers 111189056 113286208 :=
  covers_five 111189056 256 4096 precision53 (by decide) (by decide) pass53.down

private def precision54 : ℕ := 0x5443442443343342224354232234325354433435235234343433445333332332433253553432344244432324332343343543334233335321362554323443533433424323322322232223332633323254322443333343333576223634523232332432534434364332633532333633343243233325354423424424342833324223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass54 : PLift (vtest5 113286208 256 4096 precision54 = true) := ⟨by decide +kernel⟩
private theorem block54 : Covers 113286208 115383360 :=
  covers_five 113286208 256 4096 precision54 (by decide) (by decide) pass54.down

private def precision55 : ℕ := 0x3222334424434243344353232334333233725234253433422334442223346632125244232445245244224453544333344343326333422433342333334453332233423333542424233223235342323463332343423372425432333353543545324522333232243423433235335353122453342323243456322534246324434423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass55 : PLift (vtest5 115383360 256 4096 precision55 = true) := ⟨by decide +kernel⟩
private theorem block55 : Covers 115383360 117480512 :=
  covers_five 115383360 256 4096 precision55 (by decide) (by decide) pass55.down

private def precision56 : ℕ := 0x5332436254234223754574233443345343244742453332322423443232352343335334344813233223333324342443332333422456222332333334334223435342345333432332345352233632533443232224452354932644442365335442642344553574325423332422433342333334333334433432533333333444323524
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass56 : PLift (vtest5 117480512 256 4096 precision56 = true) := ⟨by decide +kernel⟩
private theorem block56 : Covers 117480512 119577664 :=
  covers_five 117480512 256 4096 precision56 (by decide) (by decide) pass56.down

private def precision57 : ℕ := 0x4443232244433432342454256332253233243323322234554334452432423412243443343423332423335233223323342343435233225243334232453335332242336253343433145423332326244253232552355366343343473324453432533532333323445333444322333353233432224532456533234331364343533243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass57 : PLift (vtest5 119577664 256 4096 precision57 = true) := ⟨by decide +kernel⟩
private theorem block57 : Covers 119577664 121674816 :=
  covers_five 119577664 256 4096 precision57 (by decide) (by decide) pass57.down

private def precision58 : ℕ := 0x3223332323355313422524533344334434423322224443322233242433434333524433353353435242433324233234333324223224233473334362332233482232233327335534332332524234223432333444333343323633334333212433522436243262224524422224323533323372723233224223343543232233343224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass58 : PLift (vtest5 121674816 256 4096 precision58 = true) := ⟨by decide +kernel⟩
private theorem block58 : Covers 121674816 123771968 :=
  covers_five 121674816 256 4096 precision58 (by decide) (by decide) pass58.down

private def precision59 : ℕ := 0x3334534343442536443333532233234343455334433244463514425322224343333344322323433434624454294324633424224533333324323434442434233344333422444333367243232333354332322443443523324434446522244233542443423543233425343323333428344322345333424223334233252544344334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass59 : PLift (vtest5 123771968 256 4096 precision59 = true) := ⟨by decide +kernel⟩
private theorem block59 : Covers 123771968 125869120 :=
  covers_five 123771968 256 4096 precision59 (by decide) (by decide) pass59.down

private def precision60 : ℕ := 0x222322252334325344233253a422354232324533343243245333323323532425433254224343232236233236322341422533223325242332443344523533452223333334233432434243333442262242332333525633433433324223334222212334333233243345234343443333423324523222335333542343643323633444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass60 : PLift (vtest5 125869120 256 4096 precision60 = true) := ⟨by decide +kernel⟩
private theorem block60 : Covers 125869120 127966272 :=
  covers_five 125869120 256 4096 precision60 (by decide) (by decide) pass60.down

private def precision61 : ℕ := 0x3225545322223534322435322334443234525234524363334333442444433245252342354245234454323233246353512333624423333434432433442322334432224543234333442233233433433334244444333333423224322534453553342352423335352233324233423233452342333253362232223353533344423342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass61 : PLift (vtest5 127966272 256 4096 precision61 = true) := ⟨by decide +kernel⟩
private theorem block61 : Covers 127966272 130063424 :=
  covers_five 127966272 256 4096 precision61 (by decide) (by decide) pass61.down

private def precision62 : ℕ := 0x3324443443422323442334352243332433244354223332133233243234243435342432524324425433223445322233243333245333224622423335355224234544222233264132333225724232322232533245332223333335324332344443434733343434334433333333253463533335353432543433333324234222322352
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass62 : PLift (vtest5 130063424 256 4096 precision62 = true) := ⟨by decide +kernel⟩
private theorem block62 : Covers 130063424 132160576 :=
  covers_five 130063424 256 4096 precision62 (by decide) (by decide) pass62.down

private def precision63 : ℕ := 0x3464232443333434454242312223334443332743435432442353463443434333346333432324343323435434353544234246442344443443222235354343444232363523532324332534334444723455334322533324243337222322534334553434233344223344643343432242574332222622335222332322437344453333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass63 : PLift (vtest5 132160576 256 4096 precision63 = true) := ⟨by decide +kernel⟩
private theorem block63 : Covers 132160576 134257728 :=
  covers_five 132160576 256 4096 precision63 (by decide) (by decide) pass63.down

private def precision64 : ℕ := 0x3424443323455244244228423443253233322332323522332323243345442332224333223542544243352232413344533432834544333333324244363243243244447356333452335343433332333223332245523323333235325325434242323543245423333321335455234423534432352334434344442534323454432343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass64 : PLift (vtest5 134257728 256 4096 precision64 = true) := ⟨by decide +kernel⟩
private theorem block64 : Covers 134257728 136354880 :=
  covers_five 134257728 256 4096 precision64 (by decide) (by decide) pass64.down

private def precision65 : ℕ := 0x3a42423534324245754348336534244424324622323333524433434553434343223442332543423223422333333444331434545343352555332333324332243324243232434533544453442243335227233452223433332335234434354332353232425522533342543343233323433333322335533432523532343343233342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass65 : PLift (vtest5 136354880 256 4096 precision65 = true) := ⟨by decide +kernel⟩
private theorem block65 : Covers 136354880 138452032 :=
  covers_five 136354880 256 4096 precision65 (by decide) (by decide) pass65.down

private def precision66 : ℕ := 0x2433322233343424234423432332432333432224223433622543332432234332333323335333482456234443434333323322554234333822433934338334344323574434334324733332362334542432343332433434244536523333323522335334234343332363324445534324323344253223423463334332544333234253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass66 : PLift (vtest5 138452032 256 4096 precision66 = true) := ⟨by decide +kernel⟩
private theorem block66 : Covers 138452032 140549184 :=
  covers_five 138452032 256 4096 precision66 (by decide) (by decide) pass66.down

private def precision67 : ℕ := 0x5333324344343432443444534332234233324233432433354432333444423334453342244343443533244344244422424333333423344323453366322243334332342424233434523375333442322342643432244442245323324444323322232325342423335323244333522344333533533433324333433224353423342535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass67 : PLift (vtest5 140549184 256 4096 precision67 = true) := ⟨by decide +kernel⟩
private theorem block67 : Covers 140549184 142646336 :=
  covers_five 140549184 256 4096 precision67 (by decide) (by decide) pass67.down

private def precision68 : ℕ := 0x3332423444233764433334243423335432334353334332222342325636435343235442355243332424233232332363334454323232244342333322243422423233535323244332343435433572243533425344242233332352234233423443323455462433364232432332433235725334433323342436343435326422434352
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass68 : PLift (vtest5 142646336 256 4096 precision68 = true) := ⟨by decide +kernel⟩
private theorem block68 : Covers 142646336 144743488 :=
  covers_five 142646336 256 4096 precision68 (by decide) (by decide) pass68.down

private def precision69 : ℕ := 0x3535432512322342237363235344333354543335333334334343242222243334224232312244553433223332433542243345648333425334333324323323354244353344324442343223345344532533343433353424645233333445434243333223233242336343332454543332324523442223423244342333353322332342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass69 : PLift (vtest5 144743488 256 4096 precision69 = true) := ⟨by decide +kernel⟩
private theorem block69 : Covers 144743488 146840640 :=
  covers_five 144743488 256 4096 precision69 (by decide) (by decide) pass69.down

private def precision70 : ℕ := 0x3323433326333234323343343223232333333542434423224346323332434444233534433333323244322242423233644226333223233323243433435444424284433222322233222324353323346542272532424333322322734323333735442346344443345333442323243333432241353422443243323232224452325233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass70 : PLift (vtest5 146840640 256 4096 precision70 = true) := ⟨by decide +kernel⟩
private theorem block70 : Covers 146840640 148937792 :=
  covers_five 146840640 256 4096 precision70 (by decide) (by decide) pass70.down

private def precision71 : ℕ := 0x2554426323352223234243324244463233245435425343222534363333443453242232324552223341335233345333353324239423512426232233333242336243343323553334543443333323433552243333333233444343325643422544442322344345334463242253233243233444352343333214624353443334343424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass71 : PLift (vtest5 148937792 256 4096 precision71 = true) := ⟨by decide +kernel⟩
private theorem block71 : Covers 148937792 151034944 :=
  covers_five 148937792 256 4096 precision71 (by decide) (by decide) pass71.down

private def precision72 : ℕ := 0x4242223523452443232332232322233438454324324533343334353333463323443334355323444332633333443323322422423342232224343342424333443345333334233446343536234423243232342333343433243334323423323343524443322242425343223443422335334232335433325452242434244333333242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass72 : PLift (vtest5 151034944 256 4096 precision72 = true) := ⟨by decide +kernel⟩
private theorem block72 : Covers 151034944 153132096 :=
  covers_five 151034944 256 4096 precision72 (by decide) (by decide) pass72.down

private def precision73 : ℕ := 0x3423433353422226231334224366332552334333644324343824433223432323225233343233422332234324333334423343324233533243234343333224243473353523422333324334333333254334443433532423333333322534344233532633322244434222532332245333424423633332345233322244524334443425
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass73 : PLift (vtest5 153132096 256 4096 precision73 = true) := ⟨by decide +kernel⟩
private theorem block73 : Covers 153132096 155229248 :=
  covers_five 153132096 256 4096 precision73 (by decide) (by decide) pass73.down

private def precision74 : ℕ := 0x3223235233232453342546343254223333343333333322332442454254523322433543253232223423333333234344253343433353252445332245513234223423533635344323353343233444334423433234334533223353254623427354322543234433344534352223345323324223333423422323635333343742442432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass74 : PLift (vtest5 155229248 256 4096 precision74 = true) := ⟨by decide +kernel⟩
private theorem block74 : Covers 155229248 157326400 :=
  covers_five 155229248 256 4096 precision74 (by decide) (by decide) pass74.down

private def precision75 : ℕ := 0x2323334332222323233332354333432242332343442422246652344232233333623432345244436263334353433444352331334343535223433333352323433224434334222342423324522244233333532323342324345242233362362323344322434333333522332335233345324344224224252333333344233322242333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass75 : PLift (vtest5 157326400 256 4096 precision75 = true) := ⟨by decide +kernel⟩
private theorem block75 : Covers 157326400 159423552 :=
  covers_five 157326400 256 4096 precision75 (by decide) (by decide) pass75.down

private def precision76 : ℕ := 0x5322223426232326433232333332523422232322243223443233232432533242223358342434532332232253644334523422242334343552434233223422333232242323434423424473233322245345325235353232324525332323333262354434222442232223232323343343233443532222356322533643333336353331
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass76 : PLift (vtest5 159423552 256 4096 precision76 = true) := ⟨by decide +kernel⟩
private theorem block76 : Covers 159423552 161520704 :=
  covers_five 159423552 256 4096 precision76 (by decide) (by decide) pass76.down

private def precision77 : ℕ := 0x3232342253234325233344333332334412432342422423524335343444326433433133323443525523233234533332243424224443223333344344254342232354333332333444335325323226343323433253334242356333352333534333442434343425446339233236546323376332454324327442322234336232343422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass77 : PLift (vtest5 161520704 256 4096 precision77 = true) := ⟨by decide +kernel⟩
private theorem block77 : Covers 161520704 163617856 :=
  covers_five 161520704 256 4096 precision77 (by decide) (by decide) pass77.down

private def precision78 : ℕ := 0x342234234332354232634432344355342322442436334336323434433364243432423423643543344233344e542242332424223233343342233432224522432434223543335243336223433423522543462633235363323445552344342233522533434422322354354332342432444333355333354335333235443234343243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass78 : PLift (vtest5 163617856 256 4096 precision78 = true) := ⟨by decide +kernel⟩
private theorem block78 : Covers 163617856 165715008 :=
  covers_five 163617856 256 4096 precision78 (by decide) (by decide) pass78.down

private def precision79 : ℕ := 0x3343443243234234335543434224534332443443243223544226233423333323322333544323243333433432323333253425224322533324423454314322352532354225233424343423343434334333335346334432333333335324244242245433223364263434422433333335444325333423326323343323343334223331
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass79 : PLift (vtest5 165715008 256 4096 precision79 = true) := ⟨by decide +kernel⟩
private theorem block79 : Covers 165715008 167812160 :=
  covers_five 165715008 256 4096 precision79 (by decide) (by decide) pass79.down

private def precision80 : ℕ := 0x5532243432233464332534824333335434252232234343433223333334525425223223434352423323233533353332344222422244242334226334223343234424222333353424434422543433333534244443542225233432234442355344543324325325363243233243446222243442453323423362332342432344353243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass80 : PLift (vtest5 167812160 256 4096 precision80 = true) := ⟨by decide +kernel⟩
private theorem block80 : Covers 167812160 169909312 :=
  covers_five 167812160 256 4096 precision80 (by decide) (by decide) pass80.down

private def precision81 : ℕ := 0x3535635443234453222324323432363333424432232222354232234432574624344264126432532342264434243325233335344323344333333332433435332342432424354233432332422364232332343425442233643533524354353335524333342347244532256233233233324646253333333233334344443423344432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass81 : PLift (vtest5 169909312 256 4096 precision81 = true) := ⟨by decide +kernel⟩
private theorem block81 : Covers 169909312 172006464 :=
  covers_five 169909312 256 4096 precision81 (by decide) (by decide) pass81.down

private def precision82 : ℕ := 0x3344323433233235333433333641324633323332444222342335133533222242632345455333344623432333445423353433553333263243325432242334343544333224222233322334432323333233424344343543324433223423214334334342535634431442424442322332344233334234434542334333354332223247
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass82 : PLift (vtest5 172006464 256 4096 precision82 = true) := ⟨by decide +kernel⟩
private theorem block82 : Covers 172006464 174103616 :=
  covers_five 172006464 256 4096 precision82 (by decide) (by decide) pass82.down

private def precision83 : ℕ := 0x4242243233233333423333432423434423343523323337552424334233453333223443423355333343352224253343233436323323233424444632543533234363353424244433433343322446234333433233332453324443322362134432234333634453446433333335333234222542222432433444324322335333334332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass83 : PLift (vtest5 174103616 256 4096 precision83 = true) := ⟨by decide +kernel⟩
private theorem block83 : Covers 174103616 176200768 :=
  covers_five 174103616 256 4096 precision83 (by decide) (by decide) pass83.down

private def precision84 : ℕ := 0x3443542374534324423353413223352442533322235233234242243323344443344333363336313334243344332347324223232534222263354363323244323333544453323325244233344441333233243355223344534332445233233523342463335343223432343332234335423423433233233222333332342844338312
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass84 : PLift (vtest5 176200768 256 4096 precision84 = true) := ⟨by decide +kernel⟩
private theorem block84 : Covers 176200768 178297920 :=
  covers_five 176200768 256 4096 precision84 (by decide) (by decide) pass84.down

private def precision85 : ℕ := 0x3343343333355234324323233343373233333425333233233545242423432223333343323343234224334245222443522422333333323433434354333355443333344346333352223534323452533334344332433232222336323333322443553543532325342533235222344734653433324353333234633235554336434244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass85 : PLift (vtest5 178297920 256 4096 precision85 = true) := ⟨by decide +kernel⟩
private theorem block85 : Covers 178297920 180395072 :=
  covers_five 178297920 256 4096 precision85 (by decide) (by decide) pass85.down

private def precision86 : ℕ := 0x2444543526534346722233234433334234443233422233323323243346233232324345834532234233344322243444334543255323424244352432333323254342213743523232334443443532343323334454333235535256332343343342433343242441243444423553322343442435432224433453323232354532432312
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass86 : PLift (vtest5 180395072 256 4096 precision86 = true) := ⟨by decide +kernel⟩
private theorem block86 : Covers 180395072 182492224 :=
  covers_five 180395072 256 4096 precision86 (by decide) (by decide) pass86.down

private def precision87 : ℕ := 0x2423323535433334342434433523342333234232323342524553344243344343233422353423442723434344343433324455532443386443333446333444473232623432134343452443433322222333243244323432432225225334242332332443223432263343432233233422254244432533424533392322442323423332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass87 : PLift (vtest5 182492224 256 4096 precision87 = true) := ⟨by decide +kernel⟩
private theorem block87 : Covers 182492224 184589376 :=
  covers_five 182492224 256 4096 precision87 (by decide) (by decide) pass87.down

private def precision88 : ℕ := 0x3243334245344322244443252344332434253432232343453424347335333324333333535232344244824433344433253632442533324322535472455333333533333233623333324454253244424344444332224234343225433333523353323453343422343342534346353534322245434232352362342445442624252422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass88 : PLift (vtest5 184589376 256 4096 precision88 = true) := ⟨by decide +kernel⟩
private theorem block88 : Covers 184589376 186686528 :=
  covers_five 184589376 256 4096 precision88 (by decide) (by decide) pass88.down

private def precision89 : ℕ := 0x4342522324334233433524543234333353353434231332232333233224232465353432434333534433323434222232343353355323355543253454233433236423223456243224322324353444434324222433344334233332322233453233332442333332344323223334223323335343444244442384452323323233425323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass89 : PLift (vtest5 186686528 256 4096 precision89 = true) := ⟨by decide +kernel⟩
private theorem block89 : Covers 186686528 188783680 :=
  covers_five 186686528 256 4096 precision89 (by decide) (by decide) pass89.down

private def precision90 : ℕ := 0x4333333434333454333233435222334534343443352342235333423474333332235433333333333335553234552722232323443245332332544453232324325333433243334234335553345433323327334222333433523344623423272336333352334334332262324323333332434443345234334422324224334434345244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass90 : PLift (vtest5 188783680 256 4096 precision90 = true) := ⟨by decide +kernel⟩
private theorem block90 : Covers 188783680 190880832 :=
  covers_five 188783680 256 4096 precision90 (by decide) (by decide) pass90.down

private def precision91 : ℕ := 0x4237253323344343343444342343365343344233345333433624524333334543333432225533422323224222432356244523232242226433334233342334343423313423453322253522233433432434344334342232432423214242323243263323434536333443333234223322434553333344323464333234344342344424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass91 : PLift (vtest5 190880832 256 4096 precision91 = true) := ⟨by decide +kernel⟩
private theorem block91 : Covers 190880832 192977984 :=
  covers_five 190880832 256 4096 precision91 (by decide) (by decide) pass91.down

private def precision92 : ℕ := 0x3232543423334433353355342435443343332333356354322233354333245333332332322343323443424232524323351332232322433233323245344233234333332553343323333322343223343333433344243344332254444323354342253442634324253223322434233233243242342434343233533233723434324533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass92 : PLift (vtest5 192977984 256 4096 precision92 = true) := ⟨by decide +kernel⟩
private theorem block92 : Covers 192977984 195075136 :=
  covers_five 192977984 256 4096 precision92 (by decide) (by decide) pass92.down

private def precision93 : ℕ := 0x5533343323522335322354643332223433434244333443335433242333232456532543235242322343353343443234342363332233732365433323414422222432345324243333334323453424336334433423333352232353213323332232332322234233334262235333214233443244323333234452322223432234353232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass93 : PLift (vtest5 195075136 256 4096 precision93 = true) := ⟨by decide +kernel⟩
private theorem block93 : Covers 195075136 197172288 :=
  covers_five 195075136 256 4096 precision93 (by decide) (by decide) pass93.down

private def precision94 : ℕ := 0x4343235243332444334323332373543353324431433342635242322433242326333542355323234433332544333244532352433225332344334433383232333462342233233337233333434433433333243543255333432253322443333333335433265244542443222232533323432333323415332433232335544353433344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass94 : PLift (vtest5 197172288 256 4096 precision94 = true) := ⟨by decide +kernel⟩
private theorem block94 : Covers 197172288 199269440 :=
  covers_five 197172288 256 4096 precision94 (by decide) (by decide) pass94.down

private def precision95 : ℕ := 0x3234252223434333334755642324232333324323322525425352233432443233334635325223224633242355254324343344244543334473344342643323463354343335333444343243223343433345342333335342533233225443333332323523344333342332543334254533343333352454352422433232334234243432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass95 : PLift (vtest5 199269440 256 4096 precision95 = true) := ⟨by decide +kernel⟩
private theorem block95 : Covers 199269440 201366592 :=
  covers_five 199269440 256 4096 precision95 (by decide) (by decide) pass95.down

private def precision96 : ℕ := 0x2343332432224435445435333532434343232355333254322335244352523342534234332423365223322333334232332242224643332433123363332424343332482232335125523342433243354433425334333333325542333434344332333423434334433435434222354342233224344343432543324322333332233245
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass96 : PLift (vtest5 201366592 256 4096 precision96 = true) := ⟨by decide +kernel⟩
private theorem block96 : Covers 201366592 203463744 :=
  covers_five 201366592 256 4096 precision96 (by decide) (by decide) pass96.down

private def precision97 : ℕ := 0x6353223743234545353224243452525632243364542522322332333334333533233443334444523623234633243242332233544322432432353334242334344344343423253224565222433223333353533322635353243322233274624333322323333443322342333342433444225435343333253332224233333434733234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass97 : PLift (vtest5 203463744 256 4096 precision97 = true) := ⟨by decide +kernel⟩
private theorem block97 : Covers 203463744 205560896 :=
  covers_five 203463744 256 4096 precision97 (by decide) (by decide) pass97.down

private def precision98 : ℕ := 0x5332223233444332463332233523253532334533363222353253153245433352342333533432223343334423354442324233333343533325334453342533444322323424233543243233353424325423323353335743232532452323234344333334334232332343333635231453213235333434344322433344412343553434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass98 : PLift (vtest5 205560896 256 4096 precision98 = true) := ⟨by decide +kernel⟩
private theorem block98 : Covers 205560896 207658048 :=
  covers_five 205560896 256 4096 precision98 (by decide) (by decide) pass98.down

private def precision99 : ℕ := 0x3324434334333322453323533464323332443524263354422634323333322242334333243423533253323444243342322335452343333332443435352433223324233224233222232452532443323435533433353332224333432233853434225325333243334333433323324233332332235242434223244445236232325332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass99 : PLift (vtest5 207658048 256 4096 precision99 = true) := ⟨by decide +kernel⟩
private theorem block99 : Covers 207658048 209755200 :=
  covers_five 207658048 256 4096 precision99 (by decide) (by decide) pass99.down

private def precision100 : ℕ := 0x3333342332333424243544544354425453354463242225423354245242232341334225344242423533453533352333436334523333334432333333422324223472324344334534332334423442534223344323324342642233434433633244332353324224423263253433522322235923233243323646343344623224264234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass100 : PLift (vtest5 209755200 256 4096 precision100 = true) := ⟨by decide +kernel⟩
private theorem block100 : Covers 209755200 211852352 :=
  covers_five 209755200 256 4096 precision100 (by decide) (by decide) pass100.down

private def precision101 : ℕ := 0x3322343344342433344232932242222422723434343224534423344434242533444442224532493463333424323333345325335633232232223233443333442232235423445224233327364322723243423434332332244223352345334432232345423423524442223345336423432234433334553233333232332332228333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass101 : PLift (vtest5 211852352 256 4096 precision101 = true) := ⟨by decide +kernel⟩
private theorem block101 : Covers 211852352 213949504 :=
  covers_five 211852352 256 4096 precision101 (by decide) (by decide) pass101.down

private def precision102 : ℕ := 0x2222422333352223343423333232333234344624354345233334432243342325343242333324344335233543244255434343322324334342233333334354223433333433443434242432232333234343625254334323222352422434335355433333343343344343333333433543335332444324322234243443462522423534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass102 : PLift (vtest5 213949504 256 4096 precision102 = true) := ⟨by decide +kernel⟩
private theorem block102 : Covers 213949504 216046656 :=
  covers_five 213949504 256 4096 precision102 (by decide) (by decide) pass102.down

private def precision103 : ℕ := 0x4423334323143434423313274233543263535334345532233432345435242433224743322223342343234343725253432432324334432333324333424342323323222352325332324332332233544342332432323444633343333233334333433334333234344233323233344431226523333322224343343234323322233342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass103 : PLift (vtest5 216046656 256 4096 precision103 = true) := ⟨by decide +kernel⟩
private theorem block103 : Covers 216046656 218143808 :=
  covers_five 216046656 256 4096 precision103 (by decide) (by decide) pass103.down

private def precision104 : ℕ := 0x5243333322342253255344534423364355232242333342233234434356432442335422223343233433244244244335373222344255352535273333432233333334333225335325342324323323424334254333243233645345434532444342423332342523436422334132322163233352533233333224235342345333843343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass104 : PLift (vtest5 218143808 256 4096 precision104 = true) := ⟨by decide +kernel⟩
private theorem block104 : Covers 218143808 220240960 :=
  covers_five 218143808 256 4096 precision104 (by decide) (by decide) pass104.down

private def precision105 : ℕ := 0x6332432332244352434442443453434434245344333323333333355333344743323334322534543435343234544453323233433333132443424433243222232243342434442324333333324532333244232433342223343442424424523333335452333234443244233332223433442322434452353625326433323334532242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass105 : PLift (vtest5 220240960 256 4096 precision105 = true) := ⟨by decide +kernel⟩
private theorem block105 : Covers 220240960 222338112 :=
  covers_five 220240960 256 4096 precision105 (by decide) (by decide) pass105.down

private def precision106 : ℕ := 0x5232234324233233422442233334323323423442324222334343234425432334343353343423234324423352233333233234322532344223345323322223423553324333542337333332224655323338244423332323323224235623323232242333233322354332232744446232432334223333244253224443443332223432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass106 : PLift (vtest5 222338112 256 4096 precision106 = true) := ⟨by decide +kernel⟩
private theorem block106 : Covers 222338112 224435264 :=
  covers_five 222338112 256 4096 precision106 (by decide) (by decide) pass106.down

private def precision107 : ℕ := 0x4423334253323232332232432334423343534244323434345433352234334243235252333334324423346223334334342224433322342342334444333225333422233343433333334332573334343223324545336532452333323323422235223322243433333442343354233432332426334435323334443242722533323333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass107 : PLift (vtest5 224435264 256 4096 precision107 = true) := ⟨by decide +kernel⟩
private theorem block107 : Covers 224435264 226532416 :=
  covers_five 224435264 256 4096 precision107 (by decide) (by decide) pass107.down

private def precision108 : ℕ := 0x3243533334442363425324243322324343333454432422435323422532433224333343353253233333322543333232364223423354342462343334433435333323234233432333342333543334343343223334232523324364332322334424334333433333433542333333243334434455353233343432344434535223524424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass108 : PLift (vtest5 226532416 256 4096 precision108 = true) := ⟨by decide +kernel⟩
private theorem block108 : Covers 226532416 228629568 :=
  covers_five 226532416 256 4096 precision108 (by decide) (by decide) pass108.down

private def precision109 : ℕ := 0x3234222454224456232333233335442333442324333533323543422223324324342325333344333335443434464734443232334418322323336324433422343343523343353366223243354253533434442443444462332342423232344434255332333223234525334432333232363333452522443333333322222233532334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass109 : PLift (vtest5 228629568 256 4096 precision109 = true) := ⟨by decide +kernel⟩
private theorem block109 : Covers 228629568 230726720 :=
  covers_five 228629568 256 4096 precision109 (by decide) (by decide) pass109.down

private def precision110 : ℕ := 0x4632222353226425434332343442333323323273325343236322343334433342353343525433432412422333224233443334442524322326343442333532233423333322353333532252633233533224335342343365343254332267232335535223362332332334342334313443243342482332328244443233432343522545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass110 : PLift (vtest5 230726720 256 4096 precision110 = true) := ⟨by decide +kernel⟩
private theorem block110 : Covers 230726720 232823872 :=
  covers_five 230726720 256 4096 precision110 (by decide) (by decide) pass110.down

private def precision111 : ℕ := 0x2422544353333433564335344334323324323333543343243344444353454233234233335344343223343422245345332333343343223344333333443244433344334333233225344323435343933473352423245443532333234353334453524255332434343253223332433252343332447244442434333332222424433342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass111 : PLift (vtest5 232823872 256 4096 precision111 = true) := ⟨by decide +kernel⟩
private theorem block111 : Covers 232823872 234921024 :=
  covers_five 232823872 256 4096 precision111 (by decide) (by decide) pass111.down

private def precision112 : ℕ := 0x3223333362242234333434342354542342335434343423323475465323533432425434533333333423423232323643333334425333222433443323232524344473352343334254233333233253333442332433452242524254243333334543334262322532533334445433233423333422334434243324554322224354433326
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass112 : PLift (vtest5 234921024 256 4096 precision112 = true) := ⟨by decide +kernel⟩
private theorem block112 : Covers 234921024 237018176 :=
  covers_five 234921024 256 4096 precision112 (by decide) (by decide) pass112.down

private def precision113 : ℕ := 0x4342732324333432234332523344453552224343233343342522314333334233243442354545423422232334442333233235443233433245335343442223533333332444133445333432523633322533333335333333342243324344354332213332345242354363325444322243336323332532353334334324323342263534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass113 : PLift (vtest5 237018176 256 4096 precision113 = true) := ⟨by decide +kernel⟩
private theorem block113 : Covers 237018176 239115328 :=
  covers_five 237018176 256 4096 precision113 (by decide) (by decide) pass113.down

private def precision114 : ℕ := 0x3432235254324332552334343422231732332343314426346544233333432343446455442333324253534245534443335243344332333324444432335243324335232233223433425434453433334242233233347344233423544233453232224343322414432232246234322344352235323332352342322233432335353333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass114 : PLift (vtest5 239115328 256 4096 precision114 = true) := ⟨by decide +kernel⟩
private theorem block114 : Covers 239115328 241212480 :=
  covers_five 239115328 256 4096 precision114 (by decide) (by decide) pass114.down

private def precision115 : ℕ := 0x3332326342344435322433222334425522343343453353333323633333353444322454333343342233334344342233544333332523324223445435433333233424444222333522333332223356542333832333342553444324453335344444332232322333543563333334332535443323552322223232223533245262442347
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass115 : PLift (vtest5 241212480 256 4096 precision115 = true) := ⟨by decide +kernel⟩
private theorem block115 : Covers 241212480 243309632 :=
  covers_five 241212480 256 4096 precision115 (by decide) (by decide) pass115.down

private def precision116 : ℕ := 0x3423235432432337333434234535342352432434344322223342224335433423533423463334555424225352433222433322432343443333247462352333334443453543333233622334333323334543232323344362234432333333248344322232323222334534434233443323342363323534443333355352523234635334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass116 : PLift (vtest5 243309632 256 4096 precision116 = true) := ⟨by decide +kernel⟩
private theorem block116 : Covers 243309632 245406784 :=
  covers_five 243309632 256 4096 precision116 (by decide) (by decide) pass116.down

private def precision117 : ℕ := 0x5442535533333223334435344243435444234235333434332324344533534333234234332442232432343443234463253434433332333333322433223333333422434432454333243233324422446434432433362523243324323354722244246453354254225234343255333423433345534362232664133434333333253433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass117 : PLift (vtest5 245406784 256 4096 precision117 = true) := ⟨by decide +kernel⟩
private theorem block117 : Covers 245406784 247503936 :=
  covers_five 245406784 256 4096 precision117 (by decide) (by decide) pass117.down

private def precision118 : ℕ := 0x3236444343228433243335233334343428234533555333325324444443324546333433332334332242533322434334262252424532232325358343333423335264542423323343433334333332222332334332245462333234332344333333234223234332444423225335333233322534573423433433433643434436343374
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass118 : PLift (vtest5 247503936 256 4096 precision118 = true) := ⟨by decide +kernel⟩
private theorem block118 : Covers 247503936 249601088 :=
  covers_five 247503936 256 4096 precision118 (by decide) (by decide) pass118.down

private def precision119 : ℕ := 0x1323343324233334335434233244364353232344353324452443334334432233356334643224368332433343323442323335344254344323342343332365432324423453243343252474233333333235423443333343234434333233334623434544433352227243433333333153432333523333333543433422542435323322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass119 : PLift (vtest5 249601088 256 4096 precision119 = true) := ⟨by decide +kernel⟩
private theorem block119 : Covers 249601088 251698240 :=
  covers_five 249601088 256 4096 precision119 (by decide) (by decide) pass119.down

private def precision120 : ℕ := 0x4434233334432334434334322452335334443343326444322334248422334523333423333543253244433444433433424333534436433333532342333232434444322522334333332334422332335323343244224232234334324362345344342252222422474433443344344332544332244342333343243333238253443344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass120 : PLift (vtest5 251698240 256 4096 precision120 = true) := ⟨by decide +kernel⟩
private theorem block120 : Covers 251698240 253795392 :=
  covers_five 251698240 256 4096 precision120 (by decide) (by decide) pass120.down

private def precision121 : ℕ := 0x3235342433343243233533355432432432223253543433423544243434323325333264354244354234234424325442235244443333222344323253333522535384233324424335534434433252623322323543223323323334333335322263622325333324432343324333422463434473333533333523224642336332443333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass121 : PLift (vtest5 253795392 256 4096 precision121 = true) := ⟨by decide +kernel⟩
private theorem block121 : Covers 253795392 255892544 :=
  covers_five 253795392 256 4096 precision121 (by decide) (by decide) pass121.down

private def precision122 : ℕ := 0x2532443353335323342324342633524334445233234323445232432234542422333332443444433334433533342233544235537423223534223343343233253432433223465434243633263332433334324432342223624423352234325343324333224333235334324237336223323423445443435433434333342433343433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass122 : PLift (vtest5 255892544 256 4096 precision122 = true) := ⟨by decide +kernel⟩
private theorem block122 : Covers 255892544 257989696 :=
  covers_five 255892544 256 4096 precision122 (by decide) (by decide) pass122.down

private def precision123 : ℕ := 0x4232432243252236335334334253533344424233534434353432243232232234255433323322373525426335242323342334453333322244283233444453364322533632224223324625433342344433233523354323522443375434442556432372333452333533242334343433234332232362244334342343324353334544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass123 : PLift (vtest5 257989696 256 4096 precision123 = true) := ⟨by decide +kernel⟩
private theorem block123 : Covers 257989696 260086848 :=
  covers_five 257989696 256 4096 precision123 (by decide) (by decide) pass123.down

private def precision124 : ℕ := 0x3322451533433232432323342323322422233323734332432343442324442253464432352445543633324324222622334433323234353344433333424353523352324643323444333334235343424244232344333244433234335243327322543222335234445233332333332356433424423332233334533344423253532523
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass124 : PLift (vtest5 260086848 256 4096 precision124 = true) := ⟨by decide +kernel⟩
private theorem block124 : Covers 260086848 262184000 :=
  covers_five 260086848 256 4096 precision124 (by decide) (by decide) pass124.down

private def precision125 : ℕ := 0x3444333453433423243342823452533433434236423233435233433545323443243334444343244442323235234344334344233334442443342234344654342423534943333325433423454222433342223232234433434325532344233323235246542932222324264432244235342352443342132332536326443343322264
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass125 : PLift (vtest5 262184000 256 4096 precision125 = true) := ⟨by decide +kernel⟩
private theorem block125 : Covers 262184000 264281152 :=
  covers_five 262184000 256 4096 precision125 (by decide) (by decide) pass125.down

private def precision126 : ℕ := 0x4332235334332343234324423423333433332334233333233443323332233324333234353344532233233443323343442232442143333336332344334245334343433234324433325433535433322343333373634423343343233323522433543333322233315333334423324353333432332326333242242436453332336335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass126 : PLift (vtest5 264281152 256 4096 precision126 = true) := ⟨by decide +kernel⟩
private theorem block126 : Covers 264281152 266378304 :=
  covers_five 264281152 256 4096 precision126 (by decide) (by decide) pass126.down

private def precision127 : ℕ := 0x2344323254323434464344333424223324233333322342332325332334464235333334333222334343323535543332323332234444343542423334223334333223343222333353533243353343333533324425322233333452323233323343453333253534354322333333524433353333633423453524545322353644424243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass127 : PLift (vtest5 266378304 256 4096 precision127 = true) := ⟨by decide +kernel⟩
private theorem block127 : Covers 266378304 268475456 :=
  covers_five 266378304 256 4096 precision127 (by decide) (by decide) pass127.down

private def precision128 : ℕ := 0x3442622423362343545244433332543335433352323344324223263242253263234652433423233322336344244242333322533334633332333534332233343333623224444374322233324344333444322353533463233423333332336336333533223344434542322742333323324423325424453323524463243223333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass128 : PLift (vtest5 268475456 256 4096 precision128 = true) := ⟨by decide +kernel⟩
private theorem block128 : Covers 268475456 270572608 :=
  covers_five 268475456 256 4096 precision128 (by decide) (by decide) pass128.down

private def precision129 : ℕ := 0x2647222344632324333442343435343233463455333343353234432324332432234434362323433433333443543423432324352234333423445224353432235244332433333243343425333535423473334333334344354334345434432334434423365322234433353332633335354333543534353232223234334332235424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass129 : PLift (vtest5 270572608 256 4096 precision129 = true) := ⟨by decide +kernel⟩
private theorem block129 : Covers 270572608 272669760 :=
  covers_five 270572608 256 4096 precision129 (by decide) (by decide) pass129.down

private def precision130 : ℕ := 0x3213323533226435333235233444434222533232234332442434433324462363333343323344435323452334263343435444345343325413322454343543342622352333333344533242235332453243533233343335222324422333323334234243354436534443332333343236332235344333334222624326425622422342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass130 : PLift (vtest5 272669760 256 4096 precision130 = true) := ⟨by decide +kernel⟩
private theorem block130 : Covers 272669760 274766912 :=
  covers_five 272669760 256 4096 precision130 (by decide) (by decide) pass130.down

private def precision131 : ℕ := 0x3344233533443534244372443222342362334433432223343373432223343343346433435232432143223442332424334442422233333332223433523234332343433725444332233422332235344344232244634433334331134644335233335345323433363332423233244322333435232423343342533337352342334324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass131 : PLift (vtest5 274766912 256 4096 precision131 = true) := ⟨by decide +kernel⟩
private theorem block131 : Covers 274766912 276864064 :=
  covers_five 274766912 256 4096 precision131 (by decide) (by decide) pass131.down

private def precision132 : ℕ := 0x6352336133343324433233344223533313323346324344224443223273322444446432349244435334452434223434334432433325444334242323343332353442242352343345244542533334435434442434353444323323242233533473523233323552245445343343232333343323353522533434334332433432332333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass132 : PLift (vtest5 276864064 256 4096 precision132 = true) := ⟨by decide +kernel⟩
private theorem block132 : Covers 276864064 278961216 :=
  covers_five 276864064 256 4096 precision132 (by decide) (by decide) pass132.down

private def precision133 : ℕ := 0x43555533422424333323233234423223233334453533325453232227323332324323442442446343554243354243332352333333563243333523322423522353354324132434243333434545233453333324852323a4232232322337445323535242335442334333332342432233252444334433332432232453233423214333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass133 : PLift (vtest5 278961216 256 4096 precision133 = true) := ⟨by decide +kernel⟩
private theorem block133 : Covers 278961216 281058368 :=
  covers_five 278961216 256 4096 precision133 (by decide) (by decide) pass133.down

private def precision134 : ℕ := 0x4333433532433334434323434333545723233333343232543342431433364333333432133353222343432443222324435224232423345334233243342354532543234533334424243443333234433535533333233435332433433343335354424332233332344335325532334333232442273342433234223355223735323432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass134 : PLift (vtest5 281058368 256 4096 precision134 = true) := ⟨by decide +kernel⟩
private theorem block134 : Covers 281058368 283155520 :=
  covers_five 281058368 256 4096 precision134 (by decide) (by decide) pass134.down

private def precision135 : ℕ := 0x3523424524323333362442333233332243333233423342433432434245224133432334443534453435463333234433433432332434522323333335434532453253333544223432353327822643434443222253425324424324433336223223343333344424335624242264444533256724342335345334224334343344334533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass135 : PLift (vtest5 283155520 256 4096 precision135 = true) := ⟨by decide +kernel⟩
private theorem block135 : Covers 283155520 285252672 :=
  covers_five 283155520 256 4096 precision135 (by decide) (by decide) pass135.down

private def precision136 : ℕ := 0x3325232532535534254342353343344322332344324532233333423242332433333353345452233143423233323422333434432444335322524523323244222323235232233233243423333444332523543343342444333484343424233392333154233323522323233223334553523333344343353336334545443323443443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass136 : PLift (vtest5 285252672 256 4096 precision136 = true) := ⟨by decide +kernel⟩
private theorem block136 : Covers 285252672 287349824 :=
  covers_five 285252672 256 4096 precision136 (by decide) (by decide) pass136.down

private def precision137 : ℕ := 0x3333534335437332443323343422233235324353333424538323242333245323334433463743333223443433244232532254225322322322242223225342532264433315343333373234253733245623533522432523232242345243233433343353353343332322343343344245343325343442334352222322436333343233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass137 : PLift (vtest5 287349824 256 4096 precision137 = true) := ⟨by decide +kernel⟩
private theorem block137 : Covers 287349824 289446976 :=
  covers_five 287349824 256 4096 precision137 (by decide) (by decide) pass137.down

private def precision138 : ℕ := 0x3432442324232323433323426224446343243433443233434453534233224423243324274326562323354433332523457233333255343233223325245243333443352332332245342434423322433332332334344323343353234233422324123334243433263238333632333334222543334432233343433552453223233323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass138 : PLift (vtest5 289446976 256 4096 precision138 = true) := ⟨by decide +kernel⟩
private theorem block138 : Covers 289446976 291544128 :=
  covers_five 289446976 256 4096 precision138 (by decide) (by decide) pass138.down

private def precision139 : ℕ := 0x3446563462333333334443433444333524332522433444234352443432464433232433342261332333333432244223452124443334343353432344323423332534422273345433496253333442322235243333333333222233325323323433233555333234363252344242423343322623324335563244432342443222323332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass139 : PLift (vtest5 291544128 256 4096 precision139 = true) := ⟨by decide +kernel⟩
private theorem block139 : Covers 291544128 293641280 :=
  covers_five 291544128 256 4096 precision139 (by decide) (by decide) pass139.down

private def precision140 : ℕ := 0x2535332233335153434224342424234423333335435223233322342242333323325323346433434335333332364743445333323332423343644443322323222332224354343222324343434635532362532453234244332342344253233444444344232242343236232324336223432443233353343453432443335583234234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass140 : PLift (vtest5 293641280 256 4096 precision140 = true) := ⟨by decide +kernel⟩
private theorem block140 : Covers 293641280 295738432 :=
  covers_five 293641280 256 4096 precision140 (by decide) (by decide) pass140.down

private def precision141 : ℕ := 0x3233335433324153535332544335323434532344323333333423444553534233334333332234342334473325144242332343545134433332334232323234323522233333832243245334335533223632433362442443333423342422543423244226223344323235243224243433343332533423333433733433554432722325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass141 : PLift (vtest5 295738432 256 4096 precision141 = true) := ⟨by decide +kernel⟩
private theorem block141 : Covers 295738432 297835584 :=
  covers_five 295738432 256 4096 precision141 (by decide) (by decide) pass141.down

private def precision142 : ℕ := 0x5323332234334342332333432442645323236354432352423324355552533432433243334233233332344633524343224525524236333323333333224443333433245324333333334433232525532233332423442356323323353334533243334353234331324437224143326333454332526322244245532333433342332332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass142 : PLift (vtest5 297835584 256 4096 precision142 = true) := ⟨by decide +kernel⟩
private theorem block142 : Covers 297835584 299932736 :=
  covers_five 297835584 256 4096 precision142 (by decide) (by decide) pass142.down

private def precision143 : ℕ := 0x3434433824256333322544423854443334343333432452345542324347355326342533224333332644332322453233332434234342523332423325243433333253382344434233343433333423332333332343222336333224343432432633223434242425763233464244443433424424344423423352332354344334342332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass143 : PLift (vtest5 299932736 256 4096 precision143 = true) := ⟨by decide +kernel⟩
private theorem block143 : Covers 299932736 302029888 :=
  covers_five 299932736 256 4096 precision143 (by decide) (by decide) pass143.down

private def precision144 : ℕ := 0x3423243423235541253442224422432433344422434353343335363232335322233222352334243434314223234355332222224243525344334423553433363332234333452343223333326444322532332325232442543566334224433243233422334444413532233363521464333233334323334433223623442242331235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass144 : PLift (vtest5 302029888 256 4096 precision144 = true) := ⟨by decide +kernel⟩
private theorem block144 : Covers 302029888 304127040 :=
  covers_five 302029888 256 4096 precision144 (by decide) (by decide) pass144.down

private def precision145 : ℕ := 0x3433333333335243434332334433434534244333433233232543244352333334443441235344342343344326324413233433444225224233233453332334442345232343533233323335233433472342342333353432323623332364345344323343233247252223235433233243533234442454444333323333333334333443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass145 : PLift (vtest5 304127040 256 4096 precision145 = true) := ⟨by decide +kernel⟩
private theorem block145 : Covers 304127040 306224192 :=
  covers_five 304127040 256 4096 precision145 (by decide) (by decide) pass145.down

private def precision146 : ℕ := 0x4644334332424223253333343334554346234533423724236443642332234433263562243553334345334334323343453363422242252314332333473432326323443332434532336334433422234232633335553433333344244343335443333234221514333433233222262222452334434345376233334332323326322253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass146 : PLift (vtest5 306224192 256 4096 precision146 = true) := ⟨by decide +kernel⟩
private theorem block146 : Covers 306224192 308321344 :=
  covers_five 306224192 256 4096 precision146 (by decide) (by decide) pass146.down

private def precision147 : ℕ := 0x3334222433253333232222443443233432426313342346333232342323324234323335333355443244422243324332264323264333343543454336423524332543423432353434224234434436244223323545373433544434242342253444424633543333332564523353533234534232434332542232323442224342325434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass147 : PLift (vtest5 308321344 256 4096 precision147 = true) := ⟨by decide +kernel⟩
private theorem block147 : Covers 308321344 310418496 :=
  covers_five 308321344 256 4096 precision147 (by decide) (by decide) pass147.down

private def precision148 : ℕ := 0x4443433432233244365223442322343432733335244346543343333323244334362433643232242324444335332444283433554432234434544332442344234543333323233353324523444432234422535443253422243333373343342433334432232444437342324242422443433633323622434334224135334334252222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass148 : PLift (vtest5 310418496 256 4096 precision148 = true) := ⟨by decide +kernel⟩
private theorem block148 : Covers 310418496 312515648 :=
  covers_five 310418496 256 4096 precision148 (by decide) (by decide) pass148.down

private def precision149 : ℕ := 0x3223352363323333224244453443333282322564432335252244323433443343354233332344332253323335522233423212263343323643254443433533233336343432345222335333234432335332334223323333334324243342652342265493452331443245233543233324532233543532223233533333342533332323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass149 : PLift (vtest5 312515648 256 4096 precision149 = true) := ⟨by decide +kernel⟩
private theorem block149 : Covers 312515648 314612800 :=
  covers_five 312515648 256 4096 precision149 (by decide) (by decide) pass149.down

private def precision150 : ℕ := 0x4342222552422373532543234422455332464234333433335334334323233343332532443445345232434432342542334422332423533332333534543443334343334433233335243322222233422233434243233663235253343442333533333233443443423233322243433333323322342354535234531225433433322454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass150 : PLift (vtest5 314612800 256 4096 precision150 = true) := ⟨by decide +kernel⟩
private theorem block150 : Covers 314612800 316709952 :=
  covers_five 314612800 256 4096 precision150 (by decide) (by decide) pass150.down

private def precision151 : ℕ := 0x2422326545433243732333233234354533645243354245434433454332342433323433435432332334232342424354333243332523363423363333433423432235332223243322224423224332342444433323233232344444433322232333643344243232353423342434332342533422453433353425343435433235233545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass151 : PLift (vtest5 316709952 256 4096 precision151 = true) := ⟨by decide +kernel⟩
private theorem block151 : Covers 316709952 318807104 :=
  covers_five 316709952 256 4096 precision151 (by decide) (by decide) pass151.down

private def precision152 : ℕ := 0x5244634442332243433472343432433332423623244344343344333362462335322332432242343334452435323323243334243525335322332234432434434333346335827223323342532334223332532355334734333332434335343533235564224253333343544333422433335333424324423524232343232424543334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass152 : PLift (vtest5 318807104 256 4096 precision152 = true) := ⟨by decide +kernel⟩
private theorem block152 : Covers 318807104 320904256 :=
  covers_five 318807104 256 4096 precision152 (by decide) (by decide) pass152.down

private def precision153 : ℕ := 0x4334232423544333433243526343254426354234242433233544323342433453432242233233723344233332334522333332545544342323523342243333335352234273323544423225233222233223323332553424434352433223342623323234233724453323325353423333243433333542322554432414444434432333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass153 : PLift (vtest5 320904256 256 4096 precision153 = true) := ⟨by decide +kernel⟩
private theorem block153 : Covers 320904256 323001408 :=
  covers_five 320904256 256 4096 precision153 (by decide) (by decide) pass153.down

private def precision154 : ℕ := 0x2333533234333342333446342633453524335255324223243325664333223323236343232533332464325242334443342344282344432322332435223434343343255434239324542443453552333435442333434333633343444336242423243633563431335345322333354513233233443342242323343542233234334542
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass154 : PLift (vtest5 323001408 256 4096 precision154 = true) := ⟨by decide +kernel⟩
private theorem block154 : Covers 323001408 325098560 :=
  covers_five 323001408 256 4096 precision154 (by decide) (by decide) pass154.down

private def precision155 : ℕ := 0x4332264245544323323252444343423343423432333436433233422523233423536233354673322344622344322323445445323432333242243234555433524313433342533246234343254333533544264333334233124333254435465337432243345323332323233454733343344523523354323422234223223223336423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass155 : PLift (vtest5 325098560 256 4096 precision155 = true) := ⟨by decide +kernel⟩
private theorem block155 : Covers 325098560 327195712 :=
  covers_five 325098560 256 4096 precision155 (by decide) (by decide) pass155.down

private def precision156 : ℕ := 0x3422432463253345322242273424332452333553343334233343233232333344359423344243323235332433533434233633633325224343242473333343243334246432234343323443323326334252422233346323423433323644334325322433332374334452423333346424243344534433233335333324543333454343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass156 : PLift (vtest5 327195712 256 4096 precision156 = true) := ⟨by decide +kernel⟩
private theorem block156 : Covers 327195712 329292864 :=
  covers_five 327195712 256 4096 precision156 (by decide) (by decide) pass156.down

private def precision157 : ℕ := 0x5233333343342343343314235434333324333333242422333323425334334343343233334343435343623323343852323223444433335333324313432223234323225422354343433343333433227343223443244333332322322433433433232244433342333334434424232443224544333435435224233353334327434334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass157 : PLift (vtest5 329292864 256 4096 precision157 = true) := ⟨by decide +kernel⟩
private theorem block157 : Covers 329292864 331390016 :=
  covers_five 329292864 256 4096 precision157 (by decide) (by decide) pass157.down

private def precision158 : ℕ := 0x4434325423334333323333323433223243323324333433334645323332345342642233323433243322332243353324424242433343443462353422233333442324322333322332243253346324332323232242343333234333343233234424323334332343432322536623232322323223323333344534423362252533423422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass158 : PLift (vtest5 331390016 256 4096 precision158 = true) := ⟨by decide +kernel⟩
private theorem block158 : Covers 331390016 333487168 :=
  covers_five 331390016 256 4096 precision158 (by decide) (by decide) pass158.down

private def precision159 : ℕ := 0x3433344332443342253224342234332344324254333432353333222253243343343333436446624333443234233332244453233463243443422344333642425334342333432332332252343217534432323453242223322354332335334364434443422242432423343334227344334334443532235434433523343643524325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass159 : PLift (vtest5 333487168 256 4096 precision159 = true) := ⟨by decide +kernel⟩
private theorem block159 : Covers 333487168 335584320 :=
  covers_five 333487168 256 4096 precision159 (by decide) (by decide) pass159.down

private def precision160 : ℕ := 0x3263643322533223423543632532333223224234233432432223226345223425337343253342363322324244242232336243353443333322363332244423435233234332243432344542243443334563442334322326232334334343424433442224333323244333333333352332223433434433342333353442424743543424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass160 : PLift (vtest5 335584320 256 4096 precision160 = true) := ⟨by decide +kernel⟩
private theorem block160 : Covers 335584320 337681472 :=
  covers_five 335584320 256 4096 precision160 (by decide) (by decide) pass160.down

private def precision161 : ℕ := 0x3624334452341444443644332342442535542345344332445333231334423424323334433334443343632324323222224527222342543233443635342423232233456434243354323313224353342323232532332324433433333432235432433435343472322343322424452234342235335923423412365245332343372433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass161 : PLift (vtest5 337681472 256 4096 precision161 = true) := ⟨by decide +kernel⟩
private theorem block161 : Covers 337681472 339778624 :=
  covers_five 337681472 256 4096 precision161 (by decide) (by decide) pass161.down

private def precision162 : ℕ := 0x4444434344433343443244433246334323333243234643542433232343333563435332422324273446424336423444632244223233243432332433434233432323444422323334323243334432343332233343432222323435224236463222743423234225334333322323343433344333332438641324233433252244432444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass162 : PLift (vtest5 339778624 256 4096 precision162 = true) := ⟨by decide +kernel⟩
private theorem block162 : Covers 339778624 341875776 :=
  covers_five 339778624 256 4096 precision162 (by decide) (by decide) pass162.down

private def precision163 : ℕ := 0x4443332533524233332424333344442334446343424233343342334334244432333335323243343434333332523243236332363323444353352553423232224342342363444334353342544423345235545322344325352332333643425443324234423423254323423322423233344334722323323223222224333324443633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass163 : PLift (vtest5 341875776 256 4096 precision163 = true) := ⟨by decide +kernel⟩
private theorem block163 : Covers 341875776 343972928 :=
  covers_five 341875776 256 4096 precision163 (by decide) (by decide) pass163.down

private def precision164 : ℕ := 0x2532432432236327436342432343522333343444332353532342343443344272234342433333323542323444332243324541324233623344333232533443224334334234422333322323543543234243333575344433332333332333233234243332315343243224444332534434313634344234423334322322544243244353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass164 : PLift (vtest5 343972928 256 4096 precision164 = true) := ⟨by decide +kernel⟩
private theorem block164 : Covers 343972928 346070080 :=
  covers_five 343972928 256 4096 precision164 (by decide) (by decide) pass164.down

private def precision165 : ℕ := 0x3444542442243432343323254342232223124543423435343233253432232432324334333523222532341542423235655322342434383236242453333235332244334434343433343442432323542252323443434633243222353535333233232232342434232326365323253324432433223433245332533623335433345353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass165 : PLift (vtest5 346070080 256 4096 precision165 = true) := ⟨by decide +kernel⟩
private theorem block165 : Covers 346070080 348167232 :=
  covers_five 346070080 256 4096 precision165 (by decide) (by decide) pass165.down

private def precision166 : ℕ := 0x3332434323232335426334334343635323333324323443452332375423244324334223222463332442243353333243434352744434452334272324242432323365334382234253444344252343445445344334345345343332354333344433423443223354332452233543332423343235333533433334434426235442223423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass166 : PLift (vtest5 348167232 256 4096 precision166 = true) := ⟨by decide +kernel⟩
private theorem block166 : Covers 348167232 350264384 :=
  covers_five 348167232 256 4096 precision166 (by decide) (by decide) pass166.down

private def precision167 : ℕ := 0x4343335333332315233233454234423232434334343336333333523325333452233233433533423332343338334242842343333253242323533423426423334434332754522356437442222224324432422344433343262433341232353424542253342525244253234244522343633243242544434233534222452232234333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass167 : PLift (vtest5 350264384 256 4096 precision167 = true) := ⟨by decide +kernel⟩
private theorem block167 : Covers 350264384 352361536 :=
  covers_five 350264384 256 4096 precision167 (by decide) (by decide) pass167.down

private def precision168 : ℕ := 0x4333332225234222333334343432333244333435242343224233345343345233422323323333233424534334324524424333244353322434234235447473333323333332233523342343233253343327433353324452234343244433326544424236243523645423425243334344744333233433342433323443253234533334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass168 : PLift (vtest5 352361536 256 4096 precision168 = true) := ⟨by decide +kernel⟩
private theorem block168 : Covers 352361536 354458688 :=
  covers_five 352361536 256 4096 precision168 (by decide) (by decide) pass168.down

private def precision169 : ℕ := 0x23464245352342233444643335553233463432423342435545423334436443344642442334424475442333444334232323342332334345342333324234523234373322264324442423334343322253433444434334332342444432452a2223354424434322423334325423532444635324252434342333336246343433433253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass169 : PLift (vtest5 354458688 256 4096 precision169 = true) := ⟨by decide +kernel⟩
private theorem block169 : Covers 354458688 356555840 :=
  covers_five 354458688 256 4096 precision169 (by decide) (by decide) pass169.down

private def precision170 : ℕ := 0x2353333333233334553233352336344332433334342266233326243234343424323342322432626752433433426522345533335342433323234325334333344333223443334334244332222434233322223132323433336335533342335334333432344332453254244343533224444243533332332345443343233443224323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass170 : PLift (vtest5 356555840 256 4096 precision170 = true) := ⟨by decide +kernel⟩
private theorem block170 : Covers 356555840 358652992 :=
  covers_five 356555840 256 4096 precision170 (by decide) (by decide) pass170.down

private def precision171 : ℕ := 0x4345434442342324324343335323222133333333233223435535453232442445326243453253344344333223233524423333433535432333325442235222432322443234332643223652342353342344234322332424433442353332442444333322242333633324333446433333342331531234323332334334334332343523
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass171 : PLift (vtest5 358652992 256 4096 precision171 = true) := ⟨by decide +kernel⟩
private theorem block171 : Covers 358652992 360750144 :=
  covers_five 358652992 256 4096 precision171 (by decide) (by decide) pass171.down

private def precision172 : ℕ := 0x3222444434325246424234434442373332333423233334332326333373542343252425543343524245332334443234333343622233334333326342343333633432332242363324533333425343334332422233444543232342422344453233542356222525522332445444422433246232424232543246243353433333333234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass172 : PLift (vtest5 360750144 256 4096 precision172 = true) := ⟨by decide +kernel⟩
private theorem block172 : Covers 360750144 362847296 :=
  covers_five 360750144 256 4096 precision172 (by decide) (by decide) pass172.down

private def precision173 : ℕ := 0x5333343243543324423243343243343444432233454333432324422334533352423234224823423343334434222322433333323233436333333333224442323333222323464432532333333636345445436533333434325336333233363332334342343333334434324532335333424324433323342442423262233434424242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass173 : PLift (vtest5 362847296 256 4096 precision173 = true) := ⟨by decide +kernel⟩
private theorem block173 : Covers 362847296 364944448 :=
  covers_five 362847296 256 4096 precision173 (by decide) (by decide) pass173.down

private def precision174 : ℕ := 0x3334234224332342332352443253424434523444322353353233433542232436331323434432343233232232324423333312533353522234252344322344322534454323333342232532244252433423434241342422445324462313334232354322352232333242434533324335333523325344745343532637233245332232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass174 : PLift (vtest5 364944448 256 4096 precision174 = true) := ⟨by decide +kernel⟩
private theorem block174 : Covers 364944448 367041600 :=
  covers_five 364944448 256 4096 precision174 (by decide) (by decide) pass174.down

private def precision175 : ℕ := 0x2333443334423444223743324233333357332344334323232434473143343334333333333333323333224423332322343233334323322354532246533343244344432433213534342555332524324332344243423223444313323434242333323433434322444433433343442223432432425435444422243244322425556324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass175 : PLift (vtest5 367041600 256 4096 precision175 = true) := ⟨by decide +kernel⟩
private theorem block175 : Covers 367041600 369138752 :=
  covers_five 367041600 256 4096 precision175 (by decide) (by decide) pass175.down

private def precision176 : ℕ := 0x3232345253233333542334326335343343432534223324432224324322332433333344452433433423255223325242353442263333343433323322334324434545543323324343223235323234234343323535424234334562223323343334242522352633423323343322333342532423334432223233253535342523444236
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass176 : PLift (vtest5 369138752 256 4096 precision176 = true) := ⟨by decide +kernel⟩
private theorem block176 : Covers 369138752 371235904 :=
  covers_five 369138752 256 4096 precision176 (by decide) (by decide) pass176.down

private def precision177 : ℕ := 0x3243433233334232425443343725252422232522233433323224434432315233324332343422223446343435433437322232644343323233225333432323333333335353223245232242263626533333322334335243234443322432263373333433232342433224334313232333232233443363347266544443323333243423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass177 : PLift (vtest5 371235904 256 4096 precision177 = true) := ⟨by decide +kernel⟩
private theorem block177 : Covers 371235904 373333056 :=
  covers_five 371235904 256 4096 precision177 (by decide) (by decide) pass177.down

private def precision178 : ℕ := 0x3243332334422332433538265443334242332333247233222353334333434233244334433322233334342332223335524533224635634433343253342242342224534624333336325355333523222343433246233334332324333223442462333345424433432423353323234334323426222335322433335343433223244333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass178 : PLift (vtest5 373333056 256 4096 precision178 = true) := ⟨by decide +kernel⟩
private theorem block178 : Covers 373333056 375430208 :=
  covers_five 373333056 256 4096 precision178 (by decide) (by decide) pass178.down

private def precision179 : ℕ := 0x2344374453424443333653423343532223236365332313323443332533223334523444352322733442379524234444363333334433323443353434333233334333523323523343325343333434444323543732232543333333544223235332432535533253332323323423423423232323324523333244343433683322532425
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass179 : PLift (vtest5 375430208 256 4096 precision179 = true) := ⟨by decide +kernel⟩
private theorem block179 : Covers 375430208 377527360 :=
  covers_five 375430208 256 4096 precision179 (by decide) (by decide) pass179.down

private def precision180 : ℕ := 0x2223343342232523524432224332253343443333424334332423324242433343343363344552246423233335233343444334233343445322233432344232436442322233333225455333232223343362234323344244222352343333234323234242244844463444468253337342322523332213323333334332444213245335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass180 : PLift (vtest5 377527360 256 4096 precision180 = true) := ⟨by decide +kernel⟩
private theorem block180 : Covers 377527360 379624512 :=
  covers_five 377527360 256 4096 precision180 (by decide) (by decide) pass180.down

private def precision181 : ℕ := 0x3323342333432433437343344363543232363442423425332523442323645433334432333333423323412522344333322233532333423242435333223233334343236344522343223343224444233322334335342342733243345235333323353352532334343333333253342354634332342223253236224244232235324534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass181 : PLift (vtest5 379624512 256 4096 precision181 = true) := ⟨by decide +kernel⟩
private theorem block181 : Covers 379624512 381721664 :=
  covers_five 379624512 256 4096 precision181 (by decide) (by decide) pass181.down

private def precision182 : ℕ := 0x2426341383346344224253443342326434432324333332344232423245244333332333232943355343433342352252223542454233533263433353432342323333233233323242332334342252422242443332333342223332352233334242444232324445322523234332443233345244353324443332323653322333352263
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass182 : PLift (vtest5 381721664 256 4096 precision182 = true) := ⟨by decide +kernel⟩
private theorem block182 : Covers 381721664 383818816 :=
  covers_five 381721664 256 4096 precision182 (by decide) (by decide) pass182.down

private def precision183 : ℕ := 0x2223324224351432422233534342343443224334364436344444323344333237233354233432334232342345234233342334352252223353843534222334343333623443253333332353436334343323445443332245532532633243342234333343553332432322324253432332434242232482423432523213334746222333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass183 : PLift (vtest5 383818816 256 4096 precision183 = true) := ⟨by decide +kernel⟩
private theorem block183 : Covers 383818816 385915968 :=
  covers_five 383818816 256 4096 precision183 (by decide) (by decide) pass183.down

private def precision184 : ℕ := 0x3432334347442222253243422334332633323443334354344222333342323342345472843232444244223333253333274342342352333322334332343442632334442233424335454323323325334332444322232324353452433243333332334223343244334252342323533225333444434332332235233242343353433342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass184 : PLift (vtest5 385915968 256 4096 precision184 = true) := ⟨by decide +kernel⟩
private theorem block184 : Covers 385915968 388013120 :=
  covers_five 385915968 256 4096 precision184 (by decide) (by decide) pass184.down

private def precision185 : ℕ := 0x4332442544333625523223424543332323334234232333333353442432312334224443324224353425536364553245434343433334223423343334246333535532233423263432323336322434334322353643236522233323544535443233324344433442322334345325242335325334323242543231342334434423253333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass185 : PLift (vtest5 388013120 256 4096 precision185 = true) := ⟨by decide +kernel⟩
private theorem block185 : Covers 388013120 390110272 :=
  covers_five 388013120 256 4096 precision185 (by decide) (by decide) pass185.down

private def precision186 : ℕ := 0x3434422235334642435337455455832343253335445334423453423213453623625242453412323233343443321338336434433324322335232334353624433432453533334243363233243333243434343224462343443334333432342522323256434532332323373343252323322232333323343433342433433322343423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass186 : PLift (vtest5 390110272 256 4096 precision186 = true) := ⟨by decide +kernel⟩
private theorem block186 : Covers 390110272 392207424 :=
  covers_five 390110272 256 4096 precision186 (by decide) (by decide) pass186.down

private def precision187 : ℕ := 0x3233342343442244443424233233133443373336341124352652425233222333342424433324342333344243133344343262334922362323543422644525422242323335454433335432425243173322133333333244434334433433323343543525332335243233433342343325322233334343333231251234383537343224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass187 : PLift (vtest5 392207424 256 4096 precision187 = true) := ⟨by decide +kernel⟩
private theorem block187 : Covers 392207424 394304576 :=
  covers_five 392207424 256 4096 precision187 (by decide) (by decide) pass187.down

private def precision188 : ℕ := 0x2332322443322324238424333243433423353333435242234634433533444333634334252454333242443333354433223263333234333333533432333232533332233442334223643434223343336433432532322322546524243333434332444254456524332333332425323432433353544232322525333433233324333424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass188 : PLift (vtest5 394304576 256 4096 precision188 = true) := ⟨by decide +kernel⟩
private theorem block188 : Covers 394304576 396401728 :=
  covers_five 394304576 256 4096 precision188 (by decide) (by decide) pass188.down

private def precision189 : ℕ := 0x2263422223522353623234342344323243343543332543232352324232333534533635235334333333434352564344323235352324234323333333443333444143332343234335224323445353332333332454337232544233452242554433445333323234324243344343336333384234473155324634233352355332344245
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass189 : PLift (vtest5 396401728 256 4096 precision189 = true) := ⟨by decide +kernel⟩
private theorem block189 : Covers 396401728 398498880 :=
  covers_five 396401728 256 4096 precision189 (by decide) (by decide) pass189.down

private def precision190 : ℕ := 0x42544243342323332232543322442424433334332442543443233322144433632533334226233333342253243453524223442534344554323234544326334532423443562323233333357223443353223433b3335333543322444333332323523653435332542243334234334255244333233353444343543424332273324245
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass190 : PLift (vtest5 398498880 256 4096 precision190 = true) := ⟨by decide +kernel⟩
private theorem block190 : Covers 398498880 400596032 :=
  covers_five 398498880 256 4096 precision190 (by decide) (by decide) pass190.down

private def precision191 : ℕ := 0x2335235473422323344323233252222242232323443333352223332423422424346464324333334534334336362344334332432242346433733454344334422453453323234256324632455324422324322325442435223352354433443334323423443363454745452133643443336233322445363532245335343344333344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass191 : PLift (vtest5 400596032 256 4096 precision191 = true) := ⟨by decide +kernel⟩
private theorem block191 : Covers 400596032 402693184 :=
  covers_five 400596032 256 4096 precision191 (by decide) (by decide) pass191.down

private def precision192 : ℕ := 0x4133243333235233624324235255323343534435323344233444332223234424243346222323344444223332343433334334343434334423351333334233464273234432333234323341434233322424432244524523332442342233426334433243342412634533232312333432445343433435223535256434454372325343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass192 : PLift (vtest5 402693184 256 4096 precision192 = true) := ⟨by decide +kernel⟩
private theorem block192 : Covers 402693184 404790336 :=
  covers_five 402693184 256 4096 precision192 (by decide) (by decide) pass192.down

private def precision193 : ℕ := 0x4543234322353333643734233333543333374823423422362354327333434424452432532353233232333342444352432322244455343324422444243443322334453343423323222336242323244353333242423475347224363433352532453323223312233333235245433333326263443334422242242234234343342343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass193 : PLift (vtest5 404790336 256 4096 precision193 = true) := ⟨by decide +kernel⟩
private theorem block193 : Covers 404790336 406887488 :=
  covers_five 404790336 256 4096 precision193 (by decide) (by decide) pass193.down

private def precision194 : ℕ := 0x3623243323334533343224433354353643242443423323342334344226333323432244232643422234425332233444534342233344333424334332633363a15233324224543537332322442445234243325453254333343344134223333243324432333233243235433442434423635333333334633243442343452234333442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass194 : PLift (vtest5 406887488 256 4096 precision194 = true) := ⟨by decide +kernel⟩
private theorem block194 : Covers 406887488 408984640 :=
  covers_five 406887488 256 4096 precision194 (by decide) (by decide) pass194.down

private def precision195 : ℕ := 0x3333442343432633232323333323533333533462343532334432235422436333333334445332334454224223453263424463334465153234435435233254423242536334344383343257543433133322453324322423343523543343532332534342524325553533244332322332233544433246441322324442323343233243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass195 : PLift (vtest5 408984640 256 4096 precision195 = true) := ⟨by decide +kernel⟩
private theorem block195 : Covers 408984640 411081792 :=
  covers_five 408984640 256 4096 precision195 (by decide) (by decide) pass195.down

private def precision196 : ℕ := 0x3322323343433323423454544256334353323323343334433225133332322232334233444333245444233342443544532322343312544222442343442534422232333236333333343564422344434452533233233342344434333314434432323433324253232335243323323333344324322433243224533233224333435344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass196 : PLift (vtest5 411081792 256 4096 precision196 = true) := ⟨by decide +kernel⟩
private theorem block196 : Covers 411081792 413178944 :=
  covers_five 411081792 256 4096 precision196 (by decide) (by decide) pass196.down

private def precision197 : ℕ := 0x3342542454334224343433333234423444453332323442233332324224452432464334323444222335422443243334333335433733244263333354323432545434433123324423443532233523343242332333523423443432353336333434433323223433326432352524432343523232442254233334435333835222754572
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass197 : PLift (vtest5 413178944 256 4096 precision197 = true) := ⟨by decide +kernel⟩
private theorem block197 : Covers 413178944 415276096 :=
  covers_five 413178944 256 4096 precision197 (by decide) (by decide) pass197.down

private def precision198 : ℕ := 0x3332223543533433353342447442645453533334234324243344223233533364445324232323232433323243342462336235322435234363322233333142642332622523445433433323233343333432353243233433342335233324244244444233223223452463334233426233343435243433334235646323232334424343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass198 : PLift (vtest5 415276096 256 4096 precision198 = true) := ⟨by decide +kernel⟩
private theorem block198 : Covers 415276096 417373248 :=
  covers_five 415276096 256 4096 precision198 (by decide) (by decide) pass198.down

private def precision199 : ℕ := 0x2422532232344343322234344434233233343634243333342333234345423453442323253532344324472233333342232323324332343243434445433332353423224324333333343334335362452343232362423543333243243342344334222333324335353233226247442334235444223233254322442324324543343434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass199 : PLift (vtest5 417373248 256 4096 precision199 = true) := ⟨by decide +kernel⟩
private theorem block199 : Covers 417373248 419470400 :=
  covers_five 417373248 256 4096 precision199 (by decide) (by decide) pass199.down

private def precision200 : ℕ := 0x2332252332653333233342263423237333234434422442342243323343423432334843332245222244232344453344224223323133523333244134243334333343332434333633333424323352323224313443522333342234334253233433334332452244223424323397233243233323443342234524366324324223434245
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass200 : PLift (vtest5 419470400 256 4096 precision200 = true) := ⟨by decide +kernel⟩
private theorem block200 : Covers 419470400 421567552 :=
  covers_five 419470400 256 4096 precision200 (by decide) (by decide) pass200.down

private def precision201 : ℕ := 0x2243324324432422322433334532343332233322332223435333332444233432334233333324323243334235234334442214322336242222334342234432333453522543242344252424353334432433533342323334242342523324323242423632243222533443443253332323243342332433453333334443363253344464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass201 : PLift (vtest5 421567552 256 4096 precision201 = true) := ⟨by decide +kernel⟩
private theorem block201 : Covers 421567552 423664704 :=
  covers_five 421567552 256 4096 precision201 (by decide) (by decide) pass201.down

private def precision202 : ℕ := 0x4322422325352333325434434233222435333333332323233322532333434543224333332334633333573342244344224524323334423444233424335323424353332224323423642432443223224644333333443234342233542322322434442333433317433344524534235333453232323334334233324333325436324433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass202 : PLift (vtest5 423664704 256 4096 precision202 = true) := ⟨by decide +kernel⟩
private theorem block202 : Covers 423664704 425761856 :=
  covers_five 423664704 256 4096 precision202 (by decide) (by decide) pass202.down

private def precision203 : ℕ := 0x2243522362523342323434332542233422333553444232343422332534334224254343342245443434434222332552447443443342323333334436323334535234342424433333432325424226352424234444233324464744243232433424342333333523333442334333244343544243226342453333343363332433243444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass203 : PLift (vtest5 425761856 256 4096 precision203 = true) := ⟨by decide +kernel⟩
private theorem block203 : Covers 425761856 427859008 :=
  covers_five 425761856 256 4096 precision203 (by decide) (by decide) pass203.down

private def precision204 : ℕ := 0x2444324322223333444334252344425323452322443634243331234333442335433233323223243234442335434333433431423562433335334533352322234343533333523333822523334423153332334233233624345535343333134352442523552234323623323233333245413344334535433425232332433423342534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass204 : PLift (vtest5 427859008 256 4096 precision204 = true) := ⟨by decide +kernel⟩
private theorem block204 : Covers 427859008 429956160 :=
  covers_five 427859008 256 4096 precision204 (by decide) (by decide) pass204.down

private def precision205 : ℕ := 0x3434124243253434266232532233372242436435553233432322332722333443233463244225334432233233422542435343334442443334333333325323334343353432344333126332244342254244434252224322443274535236333543324433342322535253223333433334943324334243332442334233245424344433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass205 : PLift (vtest5 429956160 256 4096 precision205 = true) := ⟨by decide +kernel⟩
private theorem block205 : Covers 429956160 432053312 :=
  covers_five 429956160 256 4096 precision205 (by decide) (by decide) pass205.down

private def precision206 : ℕ := 0x3343334333342343233235344323334344332342232333453332343235333326335443345433324323435323352232432234334333432433334343324322435363532243554433432323253223535323253434523432233554422434443333622342235343632323422323253233323433333445433323424436423343223563
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass206 : PLift (vtest5 432053312 256 4096 precision206 = true) := ⟨by decide +kernel⟩
private theorem block206 : Covers 432053312 434150464 :=
  covers_five 432053312 256 4096 precision206 (by decide) (by decide) pass206.down

private def precision207 : ℕ := 0x3224342423344422334323222325444324426335333222233364342224223422343232333343342233333452244422343333234333222333326343243333343536346433544343334243433523285332353544332372442332332333444432333433344423324624333723444332325333452332244643233325423433354444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass207 : PLift (vtest5 434150464 256 4096 precision207 = true) := ⟨by decide +kernel⟩
private theorem block207 : Covers 434150464 436247616 :=
  covers_five 434150464 256 4096 precision207 (by decide) (by decide) pass207.down

private def precision208 : ℕ := 0x7434322343453221443542324323233434445343453342226454544534233532462352253a44433353536324242333444243382724332123434254423344424224433434325435323322331532334525333644221432324437362322243443433333233634333433432243433222433223335223233322422443223232324434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass208 : PLift (vtest5 436247616 256 4096 precision208 = true) := ⟨by decide +kernel⟩
private theorem block208 : Covers 436247616 438344768 :=
  covers_five 436247616 256 4096 precision208 (by decide) (by decide) pass208.down

private def precision209 : ℕ := 0x4234255433225342452223334344244432233633253243433332233333443423534322342443333224223433352236436334323435334323534333241333433423323353354343343243322243362232323332323344423223423633252442252324442323433323323332524235422332326243334423343653214332254433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass209 : PLift (vtest5 438344768 256 4096 precision209 = true) := ⟨by decide +kernel⟩
private theorem block209 : Covers 438344768 440441920 :=
  covers_five 438344768 256 4096 precision209 (by decide) (by decide) pass209.down

private def precision210 : ℕ := 0x4324542526433234632323323523432244224343243334433434324434233233445333532445232432333322244424434333434254233333322334543534334532333233214326633343324433543343633432532432333334233433433365233332343333432432523224346223342233544422423343333353252223473233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass210 : PLift (vtest5 440441920 256 4096 precision210 = true) := ⟨by decide +kernel⟩
private theorem block210 : Covers 440441920 442539072 :=
  covers_five 440441920 256 4096 precision210 (by decide) (by decide) pass210.down

private def precision211 : ℕ := 0x4332344544433324323264335343233433443234334234234532333353333323333342335223333352534623235322434335542333542234623343343345643343242433624343333333333233433212333433333454423822323233422322322232432334343442354234222542645364333332345534222256443342234343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass211 : PLift (vtest5 442539072 256 4096 precision211 = true) := ⟨by decide +kernel⟩
private theorem block211 : Covers 442539072 444636224 :=
  covers_five 442539072 256 4096 precision211 (by decide) (by decide) pass211.down

private def precision212 : ℕ := 0x3333424245336344532354233362334363423353445335252432324332453342334322442253243435313433264233333324423342242333132423243334345233333375423333423333235324423264533433344335323323332223444222225543246323432222325323343343553342442446242333435524346364432332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass212 : PLift (vtest5 444636224 256 4096 precision212 = true) := ⟨by decide +kernel⟩
private theorem block212 : Covers 444636224 446733376 :=
  covers_five 444636224 256 4096 precision212 (by decide) (by decide) pass212.down

private def precision213 : ℕ := 0x6242224324243244533434456454435434223323232323633243245343333554243343234225443423323242332335335522434314364233623322335334234342433333243234321332446644264233252236343433344225333452343224343533432325334323443322424354243533324322653223333353243342232233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass213 : PLift (vtest5 446733376 256 4096 precision213 = true) := ⟨by decide +kernel⟩
private theorem block213 : Covers 446733376 448830528 :=
  covers_five 446733376 256 4096 precision213 (by decide) (by decide) pass213.down

private def precision214 : ℕ := 0x2332243233332263724342454332323444423344344345343422343423423333666562343334443522633334434353343363223342444324233232352334333453245323325544332542442344235224332322233222323223234634364226233432423462222332345434435252332443235234333336332334424332533223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass214 : PLift (vtest5 448830528 256 4096 precision214 = true) := ⟨by decide +kernel⟩
private theorem block214 : Covers 448830528 450927680 :=
  covers_five 448830528 256 4096 precision214 (by decide) (by decide) pass214.down

private def precision215 : ℕ := 0x2343332435343422624235333414332265232443333334354233545334334453322353325243342433233235434355532554334234333242322322444353324523333333233253334242433333233243443243263433232333423322442233233552553434323323352245434324243544434323334532433344343343422333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass215 : PLift (vtest5 450927680 256 4096 precision215 = true) := ⟨by decide +kernel⟩
private theorem block215 : Covers 450927680 453024832 :=
  covers_five 450927680 256 4096 precision215 (by decide) (by decide) pass215.down

private def precision216 : ℕ := 0x3344432344445233424223344343332634333445432353252234426462232344433343433222324232333322432442324232334233344325333334323334453333332233253332323254244434235223232344444435442422252342323253232533323453246a52544353333224424434536343333553343254433322654434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass216 : PLift (vtest5 453024832 256 4096 precision216 = true) := ⟨by decide +kernel⟩
private theorem block216 : Covers 453024832 455121984 :=
  covers_five 453024832 256 4096 precision216 (by decide) (by decide) pass216.down

private def precision217 : ℕ := 0x3232433335224234534344443233343324333323434224222324345344423234435333234424234232323434352354543344234544342332344334434332322524443345232554332444322223233223442313433553535223443554234442332434244335325354543432222223454324353244355332533334443573443232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass217 : PLift (vtest5 455121984 256 4096 precision217 = true) := ⟨by decide +kernel⟩
private theorem block217 : Covers 455121984 457219136 :=
  covers_five 455121984 256 4096 precision217 (by decide) (by decide) pass217.down

private def precision218 : ℕ := 0x3334233232523223223234533324332223443234833442233343432432443332322334263444333332732242333433353433643374463352353242324423332234332334323423342433353644454225334233334233343246635233322333433234443333643333433233325233534455435432544333435324335334434453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass218 : PLift (vtest5 457219136 256 4096 precision218 = true) := ⟨by decide +kernel⟩
private theorem block218 : Covers 457219136 459316288 :=
  covers_five 457219136 256 4096 precision218 (by decide) (by decide) pass218.down

private def precision219 : ℕ := 0x3233532232343533433333423343233453332233245643333323446435634253625365333444343423333353233239353343433222363453334333444233236244223334242252352324245454224433335443322444542533344142234652244425353423343635343357433323343332443343323423224343544434334242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass219 : PLift (vtest5 459316288 256 4096 precision219 = true) := ⟨by decide +kernel⟩
private theorem block219 : Covers 459316288 461413440 :=
  covers_five 459316288 256 4096 precision219 (by decide) (by decide) pass219.down

private def precision220 : ℕ := 0x2443338223335224425532364544322334334333533432337444333534332333335433333343432343333333332334453342233332424323352325432323344223353225724272533323234234243343514533343324333432233335333234333433333621326342423353223232322443244253243243343333543633222343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass220 : PLift (vtest5 461413440 256 4096 precision220 = true) := ⟨by decide +kernel⟩
private theorem block220 : Covers 461413440 463510592 :=
  covers_five 461413440 256 4096 precision220 (by decide) (by decide) pass220.down

private def precision221 : ℕ := 0x3233363234423344523423333435433254545334534337443232543542334422484333353326342533233423343444473423332542253423233322452544323323354533325233223433333324442443333334432334233643333343336233334423334433543253344425442424433222233242334332343233325342223335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass221 : PLift (vtest5 463510592 256 4096 precision221 = true) := ⟨by decide +kernel⟩
private theorem block221 : Covers 463510592 465607744 :=
  covers_five 463510592 256 4096 precision221 (by decide) (by decide) pass221.down

private def precision222 : ℕ := 0x3454233424333342323333543323323342344552223273524343333334233332542333353332633223333224232221534434242441233433523335423354324233522343363443233533434333353543434533534334224442454233242433342364342242533434322433343444333323333435533344522532242342333532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass222 : PLift (vtest5 465607744 256 4096 precision222 = true) := ⟨by decide +kernel⟩
private theorem block222 : Covers 465607744 467704896 :=
  covers_five 465607744 256 4096 precision222 (by decide) (by decide) pass222.down

private def precision223 : ℕ := 0x5235323332443344335332325232332334375323334453334353333444532243525254222323333533364282324233433472535235365442345424434324335573332343224234332232233323252333344432341442333433233233433943334333333422332344423243332333323342444243332422333325323334232232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass223 : PLift (vtest5 467704896 256 4096 precision223 = true) := ⟨by decide +kernel⟩
private theorem block223 : Covers 467704896 469802048 :=
  covers_five 467704896 256 4096 precision223 (by decide) (by decide) pass223.down

private def precision224 : ℕ := 0x2345234323535433342242443446333423354532252234334456353352424443233363423242352334484336533254452532245433434622333243342324353332333333233323433343333333545332445243242323444333332553244363334233422344442234553242354334333364324333443543243533244824334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass224 : PLift (vtest5 469802048 256 4096 precision224 = true) := ⟨by decide +kernel⟩
private theorem block224 : Covers 469802048 471899200 :=
  covers_five 469802048 256 4096 precision224 (by decide) (by decide) pass224.down

private def precision225 : ℕ := 0x6532312332424243314344225365323553335443452323244233433233455322522264353245365433433235224333622322333327224635242542336243325333655444444334323543333432433424323346325733342422544334433352434333433322552225275222227324222525124234253343443345422343422334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass225 : PLift (vtest5 471899200 256 4096 precision225 = true) := ⟨by decide +kernel⟩
private theorem block225 : Covers 471899200 473996352 :=
  covers_five 471899200 256 4096 precision225 (by decide) (by decide) pass225.down

private def precision226 : ℕ := 0x4454344442334422433423333235223433323322363334433434344332533252443532344434333322443323232433323425334233323443454433342653544342433342243333432353234254243233333334334255355322442233333223323344134232432122234244822333244434542254333422424234344424433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass226 : PLift (vtest5 473996352 256 4096 precision226 = true) := ⟨by decide +kernel⟩
private theorem block226 : Covers 473996352 476093504 :=
  covers_five 473996352 256 4096 precision226 (by decide) (by decide) pass226.down

private def precision227 : ℕ := 0x3524433431432334324235422243524544332432333242325343363334454353336333543633423332441423223333544335332324333432343233332337213332333534323243524235353444242442346234423242436324343844333226333433224442353343253442423234233244233232424422253433343635332224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass227 : PLift (vtest5 476093504 256 4096 precision227 = true) := ⟨by decide +kernel⟩
private theorem block227 : Covers 476093504 478190656 :=
  covers_five 476093504 256 4096 precision227 (by decide) (by decide) pass227.down

private def precision228 : ℕ := 0x3343243345342333242223542354344346833373433354124238345352343343334424328324242223324362343233424354234243336333443324324333324332343324322343333444343352434633222234543442322234233433434332646323223332232534443223323353423242232523232433332432333346324443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass228 : PLift (vtest5 478190656 256 4096 precision228 = true) := ⟨by decide +kernel⟩
private theorem block228 : Covers 478190656 480287808 :=
  covers_five 478190656 256 4096 precision228 (by decide) (by decide) pass228.down

private def precision229 : ℕ := 0x2325622462224362324333333324233373233343432644432432323343343323235333435343533234233224374434254445373223325333344433333423543234333442343353323233433333354623533343343342432134473343433325336443343232634322342336222542334343144233132432344344352243654457
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass229 : PLift (vtest5 480287808 256 4096 precision229 = true) := ⟨by decide +kernel⟩
private theorem block229 : Covers 480287808 482384960 :=
  covers_five 480287808 256 4096 precision229 (by decide) (by decide) pass229.down

private def precision230 : ℕ := 0x3344424343333353332234533544332343332234435233323342334363432233343432246442243332522353233443354433463233662434344364422333343333234143233253382423233323243325435363238234223243232324334242223532335342532332443432245644633442322643133223434435323433333633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass230 : PLift (vtest5 482384960 256 4096 precision230 = true) := ⟨by decide +kernel⟩
private theorem block230 : Covers 482384960 484482112 :=
  covers_five 482384960 256 4096 precision230 (by decide) (by decide) pass230.down

private def precision231 : ℕ := 0x2533344233233334532333343323233325434332432323343332332332343334426244223434322462234242324243332324342442353343244734222341244533542222344333332332532233333434425244443334426332332433333343243243324333333243333244465434333236343433252633223432412343432423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass231 : PLift (vtest5 484482112 256 4096 precision231 = true) := ⟨by decide +kernel⟩
private theorem block231 : Covers 484482112 486579264 :=
  covers_five 484482112 256 4096 precision231 (by decide) (by decide) pass231.down

private def precision232 : ℕ := 0x4355353532424535334533643334332432433443323442555343746354452424332432324338533243522425332553324333344323243344233453345243223233354532233533231343323335325334452323447333333533444533323634322252322335425442333323324543443222533434242233256434343237433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass232 : PLift (vtest5 486579264 256 4096 precision232 = true) := ⟨by decide +kernel⟩
private theorem block232 : Covers 486579264 488676416 :=
  covers_five 486579264 256 4096 precision232 (by decide) (by decide) pass232.down

private def precision233 : ℕ := 0x2222233432345432224323322332334222334234333235333633233624262434463433144432332422323324232243334222353333356234233225334333226234344364333556623245322243433532344233323344543433336334322322563333343633322324234442323332224524343455333122322363332422433242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass233 : PLift (vtest5 488676416 256 4096 precision233 = true) := ⟨by decide +kernel⟩
private theorem block233 : Covers 488676416 490773568 :=
  covers_five 488676416 256 4096 precision233 (by decide) (by decide) pass233.down

private def precision234 : ℕ := 0x2423331323334223443333353332323334234343335422353336543423243435441352331333333336334323333424334443434453343535526334532432334424223333222444333323632323334324432234342233424434533243322632223343323343524563326323453433523223353331323244334232533352334242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass234 : PLift (vtest5 490773568 256 4096 precision234 = true) := ⟨by decide +kernel⟩
private theorem block234 : Covers 490773568 492870720 :=
  covers_five 490773568 256 4096 precision234 (by decide) (by decide) pass234.down

private def precision235 : ℕ := 0x2632543224434332332433333333465334343334323433323322342444336332342434332333352423337324344334342233235232533453323234244243244223333435333313423333323232443243335433434343232444233333223564232425373233333324254332354442232323533455435443334242333343323453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass235 : PLift (vtest5 492870720 256 4096 precision235 = true) := ⟨by decide +kernel⟩
private theorem block235 : Covers 492870720 494967872 :=
  covers_five 492870720 256 4096 precision235 (by decide) (by decide) pass235.down

private def precision236 : ℕ := 0x4223234324243323334334334322232362353443343522336353233334333334223343333433422323434334363543334244325534656435244232333433434231242322344254434322343523223345354223332363333224332333232333334444354333332332434333233233923233342243522333324323334445234624
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass236 : PLift (vtest5 494967872 256 4096 precision236 = true) := ⟨by decide +kernel⟩
private theorem block236 : Covers 494967872 497065024 :=
  covers_five 494967872 256 4096 precision236 (by decide) (by decide) pass236.down

private def precision237 : ℕ := 0x3334443333334333348332334342322532233324233235334132433226424322233332452334442327433435322234573234533343442343551433423533325323433343332443313322534234324323232423442332253422232333342344422343332322323335336333544342432243644342422432662336634334435333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass237 : PLift (vtest5 497065024 256 4096 precision237 = true) := ⟨by decide +kernel⟩
private theorem block237 : Covers 497065024 499162176 :=
  covers_five 497065024 256 4096 precision237 (by decide) (by decide) pass237.down

private def precision238 : ℕ := 0x3233363332333534333343542534335223533333433333332333233323423423643253555432342343242322443222422225454443434235433323434443232222533243552442335433434425343335232452232326244634443333444343443333333433423434443423344454443342423433332323425233323244234353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass238 : PLift (vtest5 499162176 256 4096 precision238 = true) := ⟨by decide +kernel⟩
private theorem block238 : Covers 499162176 501259328 :=
  covers_five 499162176 256 4096 precision238 (by decide) (by decide) pass238.down

private def precision239 : ℕ := 0x5435343632424233333433333444232253434343443344522443333323332233243455533374324335434623444343332442323444432353633224447263334443333434235445644323332343353332352632424544244442242342325444372222462232432234233333344444422553333423434323434324443323532445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass239 : PLift (vtest5 501259328 256 4096 precision239 = true) := ⟨by decide +kernel⟩
private theorem block239 : Covers 501259328 503356480 :=
  covers_five 501259328 256 4096 precision239 (by decide) (by decide) pass239.down

private def precision240 : ℕ := 0x4442233532313333343323364244322353432353524353352564222343534543424445322233234372325322223334436534434342344333234424343245323335334342534323427333343322234434324233432322323222333344433343742343453335233362234453345535633334334334334232333212342333332234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass240 : PLift (vtest5 503356480 256 4096 precision240 = true) := ⟨by decide +kernel⟩
private theorem block240 : Covers 503356480 505453632 :=
  covers_five 503356480 256 4096 precision240 (by decide) (by decide) pass240.down

private def precision241 : ℕ := 0x7234323223443335434232315423452233313422223435444334243344322432432323333334432543425424435222353433327333222223433323432324226232343442244233343333442334413463536353625424362526222424633324442344334323353532434334233415243222354433333353353323274343432232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass241 : PLift (vtest5 505453632 256 4096 precision241 = true) := ⟨by decide +kernel⟩
private theorem block241 : Covers 505453632 507550784 :=
  covers_five 505453632 256 4096 precision241 (by decide) (by decide) pass241.down

private def precision242 : ℕ := 0x2222233453332252323325342344333443343333251226522233334332344344562533422642322337335282433333432355344245353323534423324433342323343423332342224321333432243327243534234433342233333244444234343334645423344434323231344524322444332454433343423232424334432432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass242 : PLift (vtest5 507550784 256 4096 precision242 = true) := ⟨by decide +kernel⟩
private theorem block242 : Covers 507550784 509647936 :=
  covers_five 507550784 256 4096 precision242 (by decide) (by decide) pass242.down

private def precision243 : ℕ := 0x4464733423843323333434222345536324435233222335433224236243322251633234232234733324343252223323533434332324432431434234324322432333425344332333642353333323432333332234243423133233343433242236334223333342333334423323534324345423224355233344344423224333433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass243 : PLift (vtest5 509647936 256 4096 precision243 = true) := ⟨by decide +kernel⟩
private theorem block243 : Covers 509647936 511745088 :=
  covers_five 509647936 256 4096 precision243 (by decide) (by decide) pass243.down

private def precision244 : ℕ := 0x2323432424444242434233432833422334445342334323343334234413733434234353633332422433424552235336322333224423433334343524323332232445343223243432531344343333332332333214333544155438426324243633424343633534363234343433644332434544233234323274323322344333333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass244 : PLift (vtest5 511745088 256 4096 precision244 = true) := ⟨by decide +kernel⟩
private theorem block244 : Covers 511745088 513842240 :=
  covers_five 511745088 256 4096 precision244 (by decide) (by decide) pass244.down

private def precision245 : ℕ := 0x3453244332353533433352243325223343344433324444433444434243542335362234432536243342232423332523343233323333364333242332353323233332233233233343333323434444234632323425322343344345322333342332523533343334363353634365332323335333243432433356243344433363335636
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass245 : PLift (vtest5 513842240 256 4096 precision245 = true) := ⟨by decide +kernel⟩
private theorem block245 : Covers 513842240 515939392 :=
  covers_five 513842240 256 4096 precision245 (by decide) (by decide) pass245.down

private def precision246 : ℕ := 0x23433322334443433333423443324344333333233223353334443234344342343253345423334532422423323334355333533343b4436353344344244332243464533422223733432353323333553232263322334224644443333423324232323243233233443422453342243542332333354325343443342543362423543432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass246 : PLift (vtest5 515939392 256 4096 precision246 = true) := ⟨by decide +kernel⟩
private theorem block246 : Covers 515939392 518036544 :=
  covers_five 515939392 256 4096 precision246 (by decide) (by decide) pass246.down

private def precision247 : ℕ := 0x2324334232543332243536336324343433534424222534533323242323233633442222322222323433322233434423334334432453354242222224333235752332324454334355423244332454433743443433422293423253222255243363433743434422442333235434533423324654244533423232633635343433434453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass247 : PLift (vtest5 518036544 256 4096 precision247 = true) := ⟨by decide +kernel⟩
private theorem block247 : Covers 518036544 520133696 :=
  covers_five 518036544 256 4096 precision247 (by decide) (by decide) pass247.down

private def precision248 : ℕ := 0x2333423226335222332313235443333423235344332335534332323333343242334345243322324353322433422335533244422225343233422442264333233333343344443233623425463363435232333343336232333422332523343243332264423324344253344223323234225233463532233333233233433533325133
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass248 : PLift (vtest5 520133696 256 4096 precision248 = true) := ⟨by decide +kernel⟩
private theorem block248 : Covers 520133696 522230848 :=
  covers_five 520133696 256 4096 precision248 (by decide) (by decide) pass248.down

private def precision249 : ℕ := 0x3344653733334233421442332353323323532243355323235531632435225283343344322243346234254433224433234222532435232263232533253333524354344433243223425333323432333333443442422433233323245455333324332334432443243232423432336324242335247334335235322332255362323332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass249 : PLift (vtest5 522230848 256 4096 precision249 = true) := ⟨by decide +kernel⟩
private theorem block249 : Covers 522230848 524328000 :=
  covers_five 522230848 256 4096 precision249 (by decide) (by decide) pass249.down

private def precision250 : ℕ := 0x2234433542523353433442532525352134424353344221333363234253323334234335423332332324343343333228324334522333235222344333362234533444325322322433224526333343244624323533432363454233343423433422333462534333535323233434426744223331355484253544434323334543334354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass250 : PLift (vtest5 524328000 256 4096 precision250 = true) := ⟨by decide +kernel⟩
private theorem block250 : Covers 524328000 526425152 :=
  covers_five 524328000 256 4096 precision250 (by decide) (by decide) pass250.down

private def precision251 : ℕ := 0x23a3533934342422244324333233323333235233223331323542423224444352323343433322423644235333234333333343332354223444356423324424333332332432232243346453334332423332434233433437331322233333334463434224233434343253323212334223324234244323323734332323233343345253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass251 : PLift (vtest5 526425152 256 4096 precision251 = true) := ⟨by decide +kernel⟩
private theorem block251 : Covers 526425152 528522304 :=
  covers_five 526425152 256 4096 precision251 (by decide) (by decide) pass251.down

private def precision252 : ℕ := 0x2333555343324323444723323322242333254332357352426623343232322333432333442223343333324343443523352433463332334333342444252423323322352424324334332342334342333342423353442324333442363353633432433334422433323444422233234333433256334234545223333423233333223432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass252 : PLift (vtest5 528522304 256 4096 precision252 = true) := ⟨by decide +kernel⟩
private theorem block252 : Covers 528522304 530619456 :=
  covers_five 528522304 256 4096 precision252 (by decide) (by decide) pass252.down

private def precision253 : ℕ := 0x2326625235353654433323543423343435423433542343453532434355323233332423433233533434425533525327236324453343343244235433333332342323533323334333345622233333333533634443334323433322453323332324232423423232533244532432353323362542632323453225453224323333434333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass253 : PLift (vtest5 530619456 256 4096 precision253 = true) := ⟨by decide +kernel⟩
private theorem block253 : Covers 530619456 532716608 :=
  covers_five 530619456 256 4096 precision253 (by decide) (by decide) pass253.down

private def precision254 : ℕ := 0x2333344362343525334232243323333243533344323434333223224353525334433333333323222332532333324523323322333443333232343333333343522444224244343374333535324224324423323573444433524424344236443924244322334333433334324433353234543623323233264432233343223435233223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass254 : PLift (vtest5 532716608 256 4096 precision254 = true) := ⟨by decide +kernel⟩
private theorem block254 : Covers 532716608 534813760 :=
  covers_five 532716608 256 4096 precision254 (by decide) (by decide) pass254.down

private def precision255 : ℕ := 0x4534432342243433343333433344254734342333332434335422354442323423432625224452432333344353224352543552234342322132435335434232333342454344324242434552234334334434332434523233323233544331433235222324332332224233332343334433332332233432232353232534433434324234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass255 : PLift (vtest5 534813760 256 4096 precision255 = true) := ⟨by decide +kernel⟩
private theorem block255 : Covers 534813760 536910912 :=
  covers_five 534813760 256 4096 precision255 (by decide) (by decide) pass255.down

private def precision256 : ℕ := 0x3333434322522222435533344352345233253434362443343432433333422363484343363343622413333333543233332438843352334333333332234457324525442344333332233254734243424122343233223363453244332334243323734464323442323343324b33432343525554443234222232433374443424342435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass256 : PLift (vtest5 536910912 256 4096 precision256 = true) := ⟨by decide +kernel⟩
private theorem block256 : Covers 536910912 539008064 :=
  covers_five 536910912 256 4096 precision256 (by decide) (by decide) pass256.down

private def precision257 : ℕ := 0x4245733254325553343431236333235622423332244524434233435343435333223335444354422423334435394343333345254334322432322442635464234433323433325434622433242322322354322224333444532442223442333433526422333353333522234233342344332543234333424232534423453323253333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass257 : PLift (vtest5 539008064 256 4096 precision257 = true) := ⟨by decide +kernel⟩
private theorem block257 : Covers 539008064 541105216 :=
  covers_five 539008064 256 4096 precision257 (by decide) (by decide) pass257.down

private def precision258 : ℕ := 0x3344335434343323333452343562645423354432234344243543344433323426332243434342335333334253432434252454343443444443224222535333343333634335336345324434243443234355333322233334332443222342533414233433223323433324438333233242253333342222233322226333435243432342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass258 : PLift (vtest5 541105216 256 4096 precision258 = true) := ⟨by decide +kernel⟩
private theorem block258 : Covers 541105216 543202368 :=
  covers_five 541105216 256 4096 precision258 (by decide) (by decide) pass258.down

private def precision259 : ℕ := 0x4533543333262333334533373334332233344243434253542623233255233325324235443423433333333434434443433444232523423342233453224232433233232233532332332323323221444441534432434423444345333434533243353322332335443444223333335224332323333223332334232233424622242344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass259 : PLift (vtest5 543202368 256 4096 precision259 = true) := ⟨by decide +kernel⟩
private theorem block259 : Covers 543202368 545299520 :=
  covers_five 543202368 256 4096 precision259 (by decide) (by decide) pass259.down

private def precision260 : ℕ := 0x3334246454331343433222532334233362342243634432323344243234323352343352234322362422325344454364232243343342343252324333324432424332323432243354233522533412233233463433332452433343333344434353434323544323235234342332353244523324424522434a53333223433643334234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass260 : PLift (vtest5 545299520 256 4096 precision260 = true) := ⟨by decide +kernel⟩
private theorem block260 : Covers 545299520 547396672 :=
  covers_five 545299520 256 4096 precision260 (by decide) (by decide) pass260.down

private def precision261 : ℕ := 0x4422343433234333234234323623333734522352322345954432325222532342433523342235333334454533234343433452435322523343433334343433443323332232244323233322314342354423233434334322363343435324343222233122323332432324334383323455222244624773232322243735223327224336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass261 : PLift (vtest5 547396672 256 4096 precision261 = true) := ⟨by decide +kernel⟩
private theorem block261 : Covers 547396672 549493824 :=
  covers_five 547396672 256 4096 precision261 (by decide) (by decide) pass261.down

private def precision262 : ℕ := 0x4344335343413243423223623264234332323233442244453334334543363424433232343455332333432223232424432343523445223743323434334324336434264432523354332334252243434333633223443233232334443333333323524424333223444343233223335333342323333333423243224133343442344423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass262 : PLift (vtest5 549493824 256 4096 precision262 = true) := ⟨by decide +kernel⟩
private theorem block262 : Covers 549493824 551590976 :=
  covers_five 549493824 256 4096 precision262 (by decide) (by decide) pass262.down

private def precision263 : ℕ := 0x2222342233344233224244252223254253432335352323323223322334333332633422335343533333333342344346423233342332332433225332333433422264321334464322425227333533732335333223433373542245244222623452433334333322322434334332333248294364343323233432322543423334343524
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass263 : PLift (vtest5 551590976 256 4096 precision263 = true) := ⟨by decide +kernel⟩
private theorem block263 : Covers 551590976 553688128 :=
  covers_five 551590976 256 4096 precision263 (by decide) (by decide) pass263.down

private def precision264 : ℕ := 0x3333353323334733243322232246232343225233634523423335223533633423262226424422443243242223425334343434324444333333454332343334343323242344224433343424332244335334244424326344433332335243534433343333343532254532224523324323343333224233325422354333362431434532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass264 : PLift (vtest5 553688128 256 4096 precision264 = true) := ⟨by decide +kernel⟩
private theorem block264 : Covers 553688128 555785280 :=
  covers_five 553688128 256 4096 precision264 (by decide) (by decide) pass264.down

private def precision265 : ℕ := 0x3244246453442534342436333533333523332235343324455333332232345221232232334222334343434332333433444353334233423343334333432343234232334435334443333232333253343234343435324232233342424444453354334323522333322434224434242234243325433344324233233322433222324232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass265 : PLift (vtest5 555785280 256 4096 precision265 = true) := ⟨by decide +kernel⟩
private theorem block265 : Covers 555785280 557882432 :=
  covers_five 555785280 256 4096 precision265 (by decide) (by decide) pass265.down

private def precision266 : ℕ := 0x2444233335423535454232333323335324433233424344533344353453244543422365244243233333223343352335232324335253323222345335444434252333542342322444332325422233243432323334553434352433323545324333336325434274433334332433243443334223522233443433424223432336325444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass266 : PLift (vtest5 557882432 256 4096 precision266 = true) := ⟨by decide +kernel⟩
private theorem block266 : Covers 557882432 559979584 :=
  covers_five 557882432 256 4096 precision266 (by decide) (by decide) pass266.down

private def precision267 : ℕ := 0x3333324433324133434232353234453233324633235343334334432435333234243234424322325352424344344423333444354234346224332324543433323322524534433233332742234333344335545354335442442333434433323342442332423343233323544435243475343232332323333424333242322533232243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass267 : PLift (vtest5 559979584 256 4096 precision267 = true) := ⟨by decide +kernel⟩
private theorem block267 : Covers 559979584 562076736 :=
  covers_five 559979584 256 4096 precision267 (by decide) (by decide) pass267.down

private def precision268 : ℕ := 0x3322434353435332435235332532425343324222443333333332533333443323332232232353343444432462432223333233334332252436434333542524433344243432323423422621242634434335332433442323522162342323334343335454433623433236454332323323523524335533342464332324443353231645
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass268 : PLift (vtest5 562076736 256 4096 precision268 = true) := ⟨by decide +kernel⟩
private theorem block268 : Covers 562076736 564173888 :=
  covers_five 562076736 256 4096 precision268 (by decide) (by decide) pass268.down

private def precision269 : ℕ := 0x4333424334333643334423334332323353432323535232622338523363233223333533443934534523532353225532353235333243232435443354453434562333242433635542232433242253335224332344333332442252433323333332433344254433242254443432627343443323433223232243232422442354425524
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass269 : PLift (vtest5 564173888 256 4096 precision269 = true) := ⟨by decide +kernel⟩
private theorem block269 : Covers 564173888 566271040 :=
  covers_five 564173888 256 4096 precision269 (by decide) (by decide) pass269.down

private def precision270 : ℕ := 0x4233463443453333224443322445324223334383333233322323352233333323334334622333344425233324224432322223434432333224335412433433624664323532333443632242322328443544443424233334245233246336337334342334734333252353324454333433332233323523433532232443423563233522
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass270 : PLift (vtest5 566271040 256 4096 precision270 = true) := ⟨by decide +kernel⟩
private theorem block270 : Covers 566271040 568368192 :=
  covers_five 566271040 256 4096 precision270 (by decide) (by decide) pass270.down

private def precision271 : ℕ := 0x3453422363333333332a23243234643352245235343244344333323332432533542437344463243223232242342223442233435233235322355222234442334333443542354334434343233443325234333323434344323332343333333344334634334232424224243632352324635445433542353332443435233344335323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass271 : PLift (vtest5 568368192 256 4096 precision271 = true) := ⟨by decide +kernel⟩
private theorem block271 : Covers 568368192 570465344 :=
  covers_five 568368192 256 4096 precision271 (by decide) (by decide) pass271.down

private def precision272 : ℕ := 0x3353443344344633334343254234533353344343243343325333272434233333334354333242544343332345343342323342334233332322324331335333347342335334424343333225235242343332252533453323432423323242333353333432434523323323233353333352342242252436243333333323233233343434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass272 : PLift (vtest5 570465344 256 4096 precision272 = true) := ⟨by decide +kernel⟩
private theorem block272 : Covers 570465344 572562496 :=
  covers_five 570465344 256 4096 precision272 (by decide) (by decide) pass272.down

private def precision273 : ℕ := 0x3323433444335353253342342224435323353256433524344553454513433524333222334334524262143333342243422323333524343234246234422445334333234434423433343234334334543434332334332335453543334553432342552532423333235223733545234323433334335353363423245364454342333463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass273 : PLift (vtest5 572562496 256 4096 precision273 = true) := ⟨by decide +kernel⟩
private theorem block273 : Covers 572562496 574659648 :=
  covers_five 572562496 256 4096 precision273 (by decide) (by decide) pass273.down

private def precision274 : ℕ := 0x3535334233335342434145233223322335233334333334235523334235273533433332342354423364333423234424423333334333622424433332343334332333334322443332443343324334224375343333733233423333324356442333333362454424243345442324322322344322335442323323233334332324223333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass274 : PLift (vtest5 574659648 256 4096 precision274 = true) := ⟨by decide +kernel⟩
private theorem block274 : Covers 574659648 576756800 :=
  covers_five 574659648 256 4096 precision274 (by decide) (by decide) pass274.down

private def precision275 : ℕ := 0x4324234253334253334453434232323323353333333333223323622433335353334463243336735444322234323423532245242225434234332323432232322335233334224422333236424333223333234335533332323244522443212424223322251321233542444334532233324343453234263435433353323433643323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass275 : PLift (vtest5 576756800 256 4096 precision275 = true) := ⟨by decide +kernel⟩
private theorem block275 : Covers 576756800 578853952 :=
  covers_five 576756800 256 4096 precision275 (by decide) (by decide) pass275.down

private def precision276 : ℕ := 0x3532334433433223222232432356443463443224323343334323342264234232354432433352343232264233526334224333343433543322335345334343336333543243235343264422435924325323234244662534323435332334234442432343535222443424344432322224422335562442253333332334352414543444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass276 : PLift (vtest5 578853952 256 4096 precision276 = true) := ⟨by decide +kernel⟩
private theorem block276 : Covers 578853952 580951104 :=
  covers_five 578853952 256 4096 precision276 (by decide) (by decide) pass276.down

private def precision277 : ℕ := 0x4333422533422343433233324333222343424333233322233343364334433333234444476352425323343323341324242554324424332335332323433233325442343522323234223442267343322273344323444622333333232434533423233344143336333332443264333233424332574122233543332234552232243322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass277 : PLift (vtest5 580951104 256 4096 precision277 = true) := ⟨by decide +kernel⟩
private theorem block277 : Covers 580951104 583048256 :=
  covers_five 580951104 256 4096 precision277 (by decide) (by decide) pass277.down

private def precision278 : ℕ := 0x3433453353535324424423334354243336332233425542352422333234326253333333324332225244443443623454233323323444434244233324233323333221633765353243443222432462473223433433225435333342351324233423344345433323424323244332233433433256453333323354335432334333835432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass278 : PLift (vtest5 583048256 256 4096 precision278 = true) := ⟨by decide +kernel⟩
private theorem block278 : Covers 583048256 585145408 :=
  covers_five 583048256 256 4096 precision278 (by decide) (by decide) pass278.down

private def precision279 : ℕ := 0x3324333234233254443631424444552433333622333343233423435454243332323224344233433423332434323432434426744433233327444243234333234322353323347332343445243453324325333242422324543325432383333333443733443243332434336432325432336233235233433523343422354552443342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass279 : PLift (vtest5 585145408 256 4096 precision279 = true) := ⟨by decide +kernel⟩
private theorem block279 : Covers 585145408 587242560 :=
  covers_five 585145408 256 4096 precision279 (by decide) (by decide) pass279.down

private def precision280 : ℕ := 0x3222443224254344232233255432332423335226332342433334425443333334332233224243363523332232223434334344333223432323324463235334336622232334324334336533332436342433323234232332232333233323345344342335243523322373453323334332553542334132513333434424332234243433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass280 : PLift (vtest5 587242560 256 4096 precision280 = true) := ⟨by decide +kernel⟩
private theorem block280 : Covers 587242560 589339712 :=
  covers_five 587242560 256 4096 precision280 (by decide) (by decide) pass280.down

private def precision281 : ℕ := 0x2222434434324333435423332343343633343323433463234424244334222334343342223343543243642235234332333324553252324434233433337242334443252235332333332433333333343322353334523423344333525252544442344323344333313453242424483233434354423243353252535433434235453224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass281 : PLift (vtest5 589339712 256 4096 precision281 = true) := ⟨by decide +kernel⟩
private theorem block281 : Covers 589339712 591436864 :=
  covers_five 589339712 256 4096 precision281 (by decide) (by decide) pass281.down

private def precision282 : ℕ := 0x2235243235333243333433323523223255262333333533334233234343433224423344324433343423423233322425264332322235334342324323342443322433433443334343323432435233333522333845333354434343322222242432433333223523333534432342333234533433432354434243433442353262383536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass282 : PLift (vtest5 591436864 256 4096 precision282 = true) := ⟨by decide +kernel⟩
private theorem block282 : Covers 591436864 593534016 :=
  covers_five 591436864 256 4096 precision282 (by decide) (by decide) pass282.down

private def precision283 : ℕ := 0x2323444532243322522333333343366433343234332532335234743233342342336433343333422342363353434443225343422344344213232334335433243324432234522223432444223344244234233347434444852332423343223422242334333443432233433322343322333332433323344333342334233333533522
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass283 : PLift (vtest5 593534016 256 4096 precision283 = true) := ⟨by decide +kernel⟩
private theorem block283 : Covers 593534016 595631168 :=
  covers_five 593534016 256 4096 precision283 (by decide) (by decide) pass283.down

private def precision284 : ℕ := 0x3433423342243432224433333343243432322623436323233844322243324422333227233324342232322444542344343232424244363273333432443323234214432338325333324234344346332333333533224345323543223544643423336343333333323532636344269634333324323444432234233442335524332323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass284 : PLift (vtest5 595631168 256 4096 precision284 = true) := ⟨by decide +kernel⟩
private theorem block284 : Covers 595631168 597728320 :=
  covers_five 595631168 256 4096 precision284 (by decide) (by decide) pass284.down

private def precision285 : ℕ := 0x3335224435423254234622242432453132433232424333244232334234543243524323344323343253523433732323332333322323345426433234453334335233422332733323333333332434332223333433342344252233432623353454342334223424453333323225433432333645323322351323435244435923445364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass285 : PLift (vtest5 597728320 256 4096 precision285 = true) := ⟨by decide +kernel⟩
private theorem block285 : Covers 597728320 599825472 :=
  covers_five 597728320 256 4096 precision285 (by decide) (by decide) pass285.down

private def precision286 : ℕ := 0x4223623432343343253345343322343333233532546343333343245335335323632543353243333523443324533223454123332234344333354333324325232433632222333243323633532233444242343432352432243423334223333242323433433242328333533326443233432364334333532333353383332252334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass286 : PLift (vtest5 599825472 256 4096 precision286 = true) := ⟨by decide +kernel⟩
private theorem block286 : Covers 599825472 601922624 :=
  covers_five 599825472 256 4096 precision286 (by decide) (by decide) pass286.down

private def precision287 : ℕ := 0x5452214534243334442234324333433333344443342344435243332545334334323245543323333213222323324243442424324363433454344344255243244123553634243453334442434225332534234324323325334344342444423313534434344244333333452432423544433233524232243442333424333244244633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass287 : PLift (vtest5 601922624 256 4096 precision287 = true) := ⟨by decide +kernel⟩
private theorem block287 : Covers 601922624 604019776 :=
  covers_five 601922624 256 4096 precision287 (by decide) (by decide) pass287.down

private def precision288 : ℕ := 0x2434233325463343452344333343333336333432431424433342333242332733242324435224423343243434316373233422135435454334434326442323342343443223333334324435423333343433532636423333333233435433321433333232663324433543342323333342447544233423333346333234332523433235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass288 : PLift (vtest5 604019776 256 4096 precision288 = true) := ⟨by decide +kernel⟩
private theorem block288 : Covers 604019776 606116928 :=
  covers_five 604019776 256 4096 precision288 (by decide) (by decide) pass288.down

private def precision289 : ℕ := 0x4323333448343325324333354535232442234234322444344333326324543334334244343233434332343323335332333353534344524534343242533435333433333344433236333335254334322262323235443344232423333433424424334336342373333232332448333353431434333331447433232225332362432632
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass289 : PLift (vtest5 606116928 256 4096 precision289 = true) := ⟨by decide +kernel⟩
private theorem block289 : Covers 606116928 608214080 :=
  covers_five 606116928 256 4096 precision289 (by decide) (by decide) pass289.down

private def precision290 : ℕ := 0x3334335433333843524334434443334423332442253342344453533422333523323452352245353333442342332435453532443335433466324334434334233325262143243544444334283344343354444323333435433245323663443352333432443254242326433323333333243343333444445323233223332332324433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass290 : PLift (vtest5 608214080 256 4096 precision290 = true) := ⟨by decide +kernel⟩
private theorem block290 : Covers 608214080 610311232 :=
  covers_five 608214080 256 4096 precision290 (by decide) (by decide) pass290.down

private def precision291 : ℕ := 0x3253434354243423334533333223333323538332454243552332336323445334325334326523234434443223432313223354432233332433323241223442233553332433373434342434433634546543345223334432344433243334342433433423342333323232353223333352322444363324224244443232374324342332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass291 : PLift (vtest5 610311232 256 4096 precision291 = true) := ⟨by decide +kernel⟩
private theorem block291 : Covers 610311232 612408384 :=
  covers_five 610311232 256 4096 precision291 (by decide) (by decide) pass291.down

private def precision292 : ℕ := 0x2343422434552233434523345232323422422343323544334333732324442223223323342422434445343332334414233334362433554234323323334332524332233353322222342242256433233422448432444323433322324543243335324235534423324333234443532232542443443253453233323424424432245353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass292 : PLift (vtest5 612408384 256 4096 precision292 = true) := ⟨by decide +kernel⟩
private theorem block292 : Covers 612408384 614505536 :=
  covers_five 612408384 256 4096 precision292 (by decide) (by decide) pass292.down

private def precision293 : ℕ := 0x2433432342434334332344333235523733542333225525433335323332434323353433335565a42124334242322342333353264245344433252223323735324343432443333412253234644333433543433353355333324342442344344224333332342433323453234334233333333323343354362253423453525352552623
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass293 : PLift (vtest5 614505536 256 4096 precision293 = true) := ⟨by decide +kernel⟩
private theorem block293 : Covers 614505536 616602688 :=
  covers_five 614505536 256 4096 precision293 (by decide) (by decide) pass293.down

private def precision294 : ℕ := 0x2424223233334324433323532354253343224332433433324443334234423354343233324335432333343433334324354334336334253233664323333322226422223323443364333423442322422323234444534443332223333362343341333322334323334333425323535423433443144423323252337643353423223433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass294 : PLift (vtest5 616602688 256 4096 precision294 = true) := ⟨by decide +kernel⟩
private theorem block294 : Covers 616602688 618699840 :=
  covers_five 616602688 256 4096 precision294 (by decide) (by decide) pass294.down

private def precision295 : ℕ := 0x4233434343344322323223423453543323242235223334532623342234223322523223123252332334563234335323543247335432254523332433564443423224333243322342522534542334323334423233255446532325343334443234445552635443244355225335334355243523443622223334533533332314354334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass295 : PLift (vtest5 618699840 256 4096 precision295 = true) := ⟨by decide +kernel⟩
private theorem block295 : Covers 618699840 620796992 :=
  covers_five 618699840 256 4096 precision295 (by decide) (by decide) pass295.down

private def precision296 : ℕ := 0x3333323325344322452333233442473443232233522443333333343333232533334242432232343343423243322424322433334434233634343324523433336334355432333334323663543342352354433214332324265223332533433264233332344234532443243333326435323244233252366257243322323248732223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass296 : PLift (vtest5 620796992 256 4096 precision296 = true) := ⟨by decide +kernel⟩
private theorem block296 : Covers 620796992 622894144 :=
  covers_five 620796992 256 4096 precision296 (by decide) (by decide) pass296.down

private def precision297 : ℕ := 0x2333243533334422325525243426543342336733322423333334533334332424233452332333233255343524243524323345343244443243342443245253353432333424442433245323455233324232323223433422346644233543433233233534343434433332453234333333243432325632332534331332224342342423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass297 : PLift (vtest5 622894144 256 4096 precision297 = true) := ⟨by decide +kernel⟩
private theorem block297 : Covers 622894144 624991296 :=
  covers_five 622894144 256 4096 precision297 (by decide) (by decide) pass297.down

private def precision298 : ℕ := 0x3424433333436354333353334334452333344433422222234263233338433643342322243424223244434334233457343233243343273335334232223532344543375333333233236354232245233522233343353442325333422535444223343524444344342232354344333535433224235545533443232253334333434222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass298 : PLift (vtest5 624991296 256 4096 precision298 = true) := ⟨by decide +kernel⟩
private theorem block298 : Covers 624991296 627088448 :=
  covers_five 624991296 256 4096 precision298 (by decide) (by decide) pass298.down

private def precision299 : ℕ := 0x3242233331334252623238452335533344333433325534434443433543234324234233326243233334444423332353424433452343532523333343244352334322433225434336422542342342223222435344332332433342233344444434442345435442254333243433443343332324335322335353334223334235432332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass299 : PLift (vtest5 627088448 256 4096 precision299 = true) := ⟨by decide +kernel⟩
private theorem block299 : Covers 627088448 629185600 :=
  covers_five 627088448 256 4096 precision299 (by decide) (by decide) pass299.down

private def precision300 : ℕ := 0x3652233124353224543323432334433342332554333223332333333434343334344243343342334423343433432333243363324434443523453253256553334253443243444223433422334441235354232444433334333433344225424343343332333336354443543342232633243543323324451454434433423433443444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass300 : PLift (vtest5 629185600 256 4096 precision300 = true) := ⟨by decide +kernel⟩
private theorem block300 : Covers 629185600 631282752 :=
  covers_five 629185600 256 4096 precision300 (by decide) (by decide) pass300.down

private def precision301 : ℕ := 0x4334363424263442434244234432233122452324323356343422323223233335423455332334434234432333243434332533543243453343334433453423328322342233264353332333224242334233235424443425452434335343642444544233334324237224334233426244432552424334354335344334344444232345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass301 : PLift (vtest5 631282752 256 4096 precision301 = true) := ⟨by decide +kernel⟩
private theorem block301 : Covers 631282752 633379904 :=
  covers_five 631282752 256 4096 precision301 (by decide) (by decide) pass301.down

private def precision302 : ℕ := 0x3233354223532332423232333343253223342233332232343334323322344232324443232343523423343342342345323234333323233322324224333322234242224352332243342332334656345335233232343222345433434274354323333433354422243333324454343543274252332343432233332743344333464323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass302 : PLift (vtest5 633379904 256 4096 precision302 = true) := ⟨by decide +kernel⟩
private theorem block302 : Covers 633379904 635477056 :=
  covers_five 633379904 256 4096 precision302 (by decide) (by decide) pass302.down

private def precision303 : ℕ := 0x4355343223323332323332234232433443332234334348323233313333444423426344233542325234452244225443333333535223434324255334325424334433523334223433325352363333433343234323343322331224252423223432544233243223432333333244544334233333322532334333332345243423458223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass303 : PLift (vtest5 635477056 256 4096 precision303 = true) := ⟨by decide +kernel⟩
private theorem block303 : Covers 635477056 637574208 :=
  covers_five 635477056 256 4096 precision303 (by decide) (by decide) pass303.down

private def precision304 : ℕ := 0x3322633523432523544424334344242342242244334523333334334363233233353523433244342543334523354322333433233433343342222233327234333333233133423323323333232334257424434353523452274245443333342254334234333423334433143422332334343433433327343334343343532533422533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass304 : PLift (vtest5 637574208 256 4096 precision304 = true) := ⟨by decide +kernel⟩
private theorem block304 : Covers 637574208 639671360 :=
  covers_five 637574208 256 4096 precision304 (by decide) (by decide) pass304.down

private def precision305 : ℕ := 0x4233523342434734225432232523444534543433344444224534423342436222344722434443344432332253242523335322425254425332234446553473332232323354354254324233423244435234332522233432534367363522422334243353454333343333336323333363424333332362343322323424334243246242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass305 : PLift (vtest5 639671360 256 4096 precision305 = true) := ⟨by decide +kernel⟩
private theorem block305 : Covers 639671360 641768512 :=
  covers_five 639671360 256 4096 precision305 (by decide) (by decide) pass305.down

private def precision306 : ℕ := 0x3344575234453254443333432333252234333233542323435542734435334233363423253332343244244323435444543333322355644233433346444333554334443322333344224343455344443552324436343246333342443232335433333134353453233342235332233342443434324533325234413283234334444265
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass306 : PLift (vtest5 641768512 256 4096 precision306 = true) := ⟨by decide +kernel⟩
private theorem block306 : Covers 641768512 643865664 :=
  covers_five 641768512 256 4096 precision306 (by decide) (by decide) pass306.down

private def precision307 : ℕ := 0x4323234565723343333723356444342334453434323334353623323324222554563233255352365423233333243322453233223353322233334522332522435425345334422343433312345333344343232332243234453444346344432542432624435442253633344473553522243334445562434443222335353323322352
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass307 : PLift (vtest5 643865664 256 4096 precision307 = true) := ⟨by decide +kernel⟩
private theorem block307 : Covers 643865664 645962816 :=
  covers_five 643865664 256 4096 precision307 (by decide) (by decide) pass307.down

private def precision308 : ℕ := 0x3533253534322233333443227243453424243334363323225424332343222343234534245333334343434444334344344242342445335335334334344354532242483442313242343334344332335335422353334543333242334453532454422423242224322232325333344434453247453332352255336534222352233453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass308 : PLift (vtest5 645962816 256 4096 precision308 = true) := ⟨by decide +kernel⟩
private theorem block308 : Covers 645962816 648059968 :=
  covers_five 645962816 256 4096 precision308 (by decide) (by decide) pass308.down

private def precision309 : ℕ := 0x2442433333323532342242542324343234232463434362363332343533335352332223333633242339422234232362836333332242333223633446223533362333333433234333333334522332324433436323333355232333533533243442333363356223235433342433324423333434233433323433533333343434335323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass309 : PLift (vtest5 648059968 256 4096 precision309 = true) := ⟨by decide +kernel⟩
private theorem block309 : Covers 648059968 650157120 :=
  covers_five 648059968 256 4096 precision309 (by decide) (by decide) pass309.down

private def precision310 : ℕ := 0x34242233534342325334224435354322335362342536235233433353234522333234242343453634333523324222243345423344333532353633333353324224233522342323434313425234245443242344333333334333335442333333233534323423363334433422334343325633333332a3344343334232337334332223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass310 : PLift (vtest5 650157120 256 4096 precision310 = true) := ⟨by decide +kernel⟩
private theorem block310 : Covers 650157120 652254272 :=
  covers_five 650157120 256 4096 precision310 (by decide) (by decide) pass310.down

private def precision311 : ℕ := 0x5443242344444334432232432422344264243233334335444344354433233245332343345333332232244543333325243247242323334223227334343433334234334223532333533533342333545426423332224343332342364393324321323374342454243234533332253334326324334244333334443232322336333344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass311 : PLift (vtest5 652254272 256 4096 precision311 = true) := ⟨by decide +kernel⟩
private theorem block311 : Covers 652254272 654351424 :=
  covers_five 652254272 256 4096 precision311 (by decide) (by decide) pass311.down

private def precision312 : ℕ := 0x3443354223362523324452443343431453543332442334243333236322253323342333422243323333433332354453434343332353425443554344343323423334443543344242533243223264333643532333333333435223522323443232253232236423643435333443342533443244352342634255334522343255534343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass312 : PLift (vtest5 654351424 256 4096 precision312 = true) := ⟨by decide +kernel⟩
private theorem block312 : Covers 654351424 656448576 :=
  covers_five 654351424 256 4096 precision312 (by decide) (by decide) pass312.down

private def precision313 : ℕ := 0x2233225364224433322242352232422334333453323333332234223352343425433233233436333334322754432252346254383324532453445333333232336334423232323627332223342344333362333243633534243424453333224443434333333332334432223333343332332233425453464244356443343443323133
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass313 : PLift (vtest5 656448576 256 4096 precision313 = true) := ⟨by decide +kernel⟩
private theorem block313 : Covers 656448576 658545728 :=
  covers_five 656448576 256 4096 precision313 (by decide) (by decide) pass313.down

private def precision314 : ℕ := 0x2423334332432223534253345343552435253233333323324332325336424232223523432423322433322322363343552443424344532334223242433433523332332322434343333333345334435324324342463244322324433435422424742323445233532533342323443344332353353363444354442432632642333352
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass314 : PLift (vtest5 658545728 256 4096 precision314 = true) := ⟨by decide +kernel⟩
private theorem block314 : Covers 658545728 660642880 :=
  covers_five 658545728 256 4096 precision314 (by decide) (by decide) pass314.down

private def precision315 : ℕ := 0x4334424342333433433342433332463432514233455445332232342543242233453224432323443233236323443223334244422254224533233434236343353422534432333323344242435334434233343434442332324433323324333254353343334433334543322332342364143335353354472633243445434323423253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass315 : PLift (vtest5 660642880 256 4096 precision315 = true) := ⟨by decide +kernel⟩
private theorem block315 : Covers 660642880 662740032 :=
  covers_five 660642880 256 4096 precision315 (by decide) (by decide) pass315.down

private def precision316 : ℕ := 0x1443313234343325353315323253322333333433652326372433245343235332333232433245333243366432534533355335342345453333324235246324522343245523256433334343333323333332543233332257343335322332242334334433233325342434334533244333324343335323338434234343535242243533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass316 : PLift (vtest5 662740032 256 4096 precision316 = true) := ⟨by decide +kernel⟩
private theorem block316 : Covers 662740032 664837184 :=
  covers_five 662740032 256 4096 precision316 (by decide) (by decide) pass316.down

private def precision317 : ℕ := 0x3334343333222424344433232543243323323423434744434342632333342342524433423553433453333344343233324243232422524435323345344355333422443442245523535334232342432333322333443333323342243423422442732454322533123433343422234424332455323433464454323332333324223234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass317 : PLift (vtest5 664837184 256 4096 precision317 = true) := ⟨by decide +kernel⟩
private theorem block317 : Covers 664837184 666934336 :=
  covers_five 664837184 256 4096 precision317 (by decide) (by decide) pass317.down

private def precision318 : ℕ := 0x4222345444233232333221423252523243352634333552232424223324233332433333364333524324444225523253235333432242223233223543325326334233333354333544323423444433463333433327334336342543345222633343122422552223335323233443232326533343523235333324332343434533233332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass318 : PLift (vtest5 666934336 256 4096 precision318 = true) := ⟨by decide +kernel⟩
private theorem block318 : Covers 666934336 669031488 :=
  covers_five 666934336 256 4096 precision318 (by decide) (by decide) pass318.down

private def precision319 : ℕ := 0x2534434433244343323234234253323323323343443224432333254624336643323323324343462324432433424533323243253234333523222523333342633373453242335432245426432243255432233243554354462245333322332424234333343333336443242232233353533333233336324232324335334335332323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass319 : PLift (vtest5 669031488 256 4096 precision319 = true) := ⟨by decide +kernel⟩
private theorem block319 : Covers 669031488 671128640 :=
  covers_five 669031488 256 4096 precision319 (by decide) (by decide) pass319.down

private def precision320 : ℕ := 0x2243344324343222242334323234233343233533633433334423323344353334344234323445425224323326532242235334445333372333443443344212335334234353235536333125323432434436332343242554333333823254344243243455432324433333337433344334244322224344232225232536345356223332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass320 : PLift (vtest5 671128640 256 4096 precision320 = true) := ⟨by decide +kernel⟩
private theorem block320 : Covers 671128640 673225792 :=
  covers_five 671128640 256 4096 precision320 (by decide) (by decide) pass320.down

private def precision321 : ℕ := 0x4522332255354233324232324343734333253223533523232444722333532333243344333343322344425332245344533443542432533653323333333223433233434333525323427442543233324344426325533333334343533452253434436332224233421443434334532336333353334434333233344123233524343442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass321 : PLift (vtest5 673225792 256 4096 precision321 = true) := ⟨by decide +kernel⟩
private theorem block321 : Covers 673225792 675322944 :=
  covers_five 673225792 256 4096 precision321 (by decide) (by decide) pass321.down

private def precision322 : ℕ := 0x4433433334356432334442325332533342223353343223222524223333343244447323433534243333333322243233245443225352334244323424532335452534323333332423344232352226333333442348234534234243333143334425543435323323443543333464244333432342342333243534343433342434323433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass322 : PLift (vtest5 675322944 256 4096 precision322 = true) := ⟨by decide +kernel⟩
private theorem block322 : Covers 675322944 677420096 :=
  covers_five 675322944 256 4096 precision322 (by decide) (by decide) pass322.down

private def precision323 : ℕ := 0x3223534433334332434333366333353463222242344324433632243532424243645243224422445342323336333533262434355323332433224524333434432433342423343342432335343342343733635343433333322323733342424423233433332243443434223324433332533534447324734524222322343443324345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass323 : PLift (vtest5 677420096 256 4096 precision323 = true) := ⟨by decide +kernel⟩
private theorem block323 : Covers 677420096 679517248 :=
  covers_five 677420096 256 4096 precision323 (by decide) (by decide) pass323.down

private def precision324 : ℕ := 0x4332234353363223322343224224433544533543743334543434344427333423242355423544432324233323343233442426324543423333422335433324344333443434534544233433534333233432443323434333332344432433246343324425233534433422333324422333353333473234533233322443332333422333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass324 : PLift (vtest5 679517248 256 4096 precision324 = true) := ⟨by decide +kernel⟩
private theorem block324 : Covers 679517248 681614400 :=
  covers_five 679517248 256 4096 precision324 (by decide) (by decide) pass324.down

private def precision325 : ℕ := 0x3351332521434333432442533333535244333534223333432422242433433344433233333443233435246233324432333323233339432323225233233462333322643323433334334324342223423354322234334322245233332332327332335322322334223433355332255224264336326343352433422425223222534532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass325 : PLift (vtest5 681614400 256 4096 precision325 = true) := ⟨by decide +kernel⟩
private theorem block325 : Covers 681614400 683711552 :=
  covers_five 681614400 256 4096 precision325 (by decide) (by decide) pass325.down

private def precision326 : ℕ := 0x2554452544232423432222336233323444323333333343325234224623255423343232535224233233542344343433332233122333453346433335332353333233332253332423344523334233332342242442253253324233462534343364423333253343434243333245333312333262252423332442432343322524436323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass326 : PLift (vtest5 683711552 256 4096 precision326 = true) := ⟨by decide +kernel⟩
private theorem block326 : Covers 683711552 685808704 :=
  covers_five 683711552 256 4096 precision326 (by decide) (by decide) pass326.down

private def precision327 : ℕ := 0x3533447332335323632332423342345324333433323363545243435533332223233432334333335334243353342732352343234254343232243444343333236332423342432323344424324423326443332324333533423234425553332233313242464333423342343323252423142243443353232233354433422333322542
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass327 : PLift (vtest5 685808704 256 4096 precision327 = true) := ⟨by decide +kernel⟩
private theorem block327 : Covers 685808704 687905856 :=
  covers_five 685808704 256 4096 precision327 (by decide) (by decide) pass327.down

private def precision328 : ℕ := 0x2343433343223325333233343433235323333752434233323244233372453543354523333333435433433342313383422324253244332434333332394233335324323424744344243343352534234632532443222333342533333333432245431544442324434335223246342344242433523323322252433222342243352334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass328 : PLift (vtest5 687905856 256 4096 precision328 = true) := ⟨by decide +kernel⟩
private theorem block328 : Covers 687905856 690003008 :=
  covers_five 687905856 256 4096 precision328 (by decide) (by decide) pass328.down

private def precision329 : ℕ := 0x4343344553253333444424623232332444443334233233335633434233335426635443345344434333223663343363343252323354323334234344322352333433264343333346323553444233333342233334223333235333333253342323363345233452245432332224253343443352232444324325333423344323232333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass329 : PLift (vtest5 690003008 256 4096 precision329 = true) := ⟨by decide +kernel⟩
private theorem block329 : Covers 690003008 692100160 :=
  covers_five 690003008 256 4096 precision329 (by decide) (by decide) pass329.down

private def precision330 : ℕ := 0x3243232246233232334445353274322344323553442532424434335235443343434223336232462352334373323423255434432344532354333645663433333333324334443333324232232525233242433264333253343224434354344324223232364462444454454322433432332223443333333333433242445323323333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass330 : PLift (vtest5 692100160 256 4096 precision330 = true) := ⟨by decide +kernel⟩
private theorem block330 : Covers 692100160 694197312 :=
  covers_five 692100160 256 4096 precision330 (by decide) (by decide) pass330.down

private def precision331 : ℕ := 0x3423332232354334343346232323235344343422273443442544423333233335433343334423433434342242434534432333234495322233542233453322334335334454454542333333632233333244433344453533533343323544453434343232333332223232333332334241243333232353222625332432334332333233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass331 : PLift (vtest5 694197312 256 4096 precision331 = true) := ⟨by decide +kernel⟩
private theorem block331 : Covers 694197312 696294464 :=
  covers_five 694197312 256 4096 precision331 (by decide) (by decide) pass331.down

private def precision332 : ℕ := 0x2343444325426343333252323638334156453234533334234313244232342325341323433333344344353445344323347343425355432433343333344635343634232533234333422423432332312325432252334224321564553235335223433563433223232232253332233346243343342334525234433522524232325343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass332 : PLift (vtest5 696294464 256 4096 precision332 = true) := ⟨by decide +kernel⟩
private theorem block332 : Covers 696294464 698391616 :=
  covers_five 696294464 256 4096 precision332 (by decide) (by decide) pass332.down

private def precision333 : ℕ := 0x4334234423333334343343333643453233454333333233344422353633433356322334423352423434223332743333345363324633343547374323543231324232335234432233223453333344234332233323433253343332332343244523323524322424333343622224313232332453543532534332554333424323653244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass333 : PLift (vtest5 698391616 256 4096 precision333 = true) := ⟨by decide +kernel⟩
private theorem block333 : Covers 698391616 700488768 :=
  covers_five 698391616 256 4096 precision333 (by decide) (by decide) pass333.down

private def precision334 : ℕ := 0x4432324344633334463543334323332322334333255432252432343362345535234242332762445533432343432323232413422323323323223224333223323344433623522442244432423522533333332645542353263235433323333335343534524222233432343432332453254253333253313332332432242322333443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass334 : PLift (vtest5 700488768 256 4096 precision334 = true) := ⟨by decide +kernel⟩
private theorem block334 : Covers 700488768 702585920 :=
  covers_five 700488768 256 4096 precision334 (by decide) (by decide) pass334.down

private def precision335 : ℕ := 0x5334233526544433544334333225434324234354424342432333433335424734424423533433524334554424434332323232432335335253232333333444333256345323435222365324242432234264343244334533343342323333342435522523443433214433324432422352323346342232323333543522333352533234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass335 : PLift (vtest5 702585920 256 4096 precision335 = true) := ⟨by decide +kernel⟩
private theorem block335 : Covers 702585920 704683072 :=
  covers_five 702585920 256 4096 precision335 (by decide) (by decide) pass335.down

private def precision336 : ℕ := 0x3434333232443345342223462232233333432433334433235744333253422323424345352423333358435524633445353333346225353223223332244224332343625533533244433633434323324364244334233473223333433234332553253232343234452433422344422425353653222333356332232534252332244334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass336 : PLift (vtest5 704683072 256 4096 precision336 = true) := ⟨by decide +kernel⟩
private theorem block336 : Covers 704683072 706780224 :=
  covers_five 704683072 256 4096 precision336 (by decide) (by decide) pass336.down

private def precision337 : ℕ := 0x2442235223233333333343334234244334443233556244342223333323543242334243332523252434235323242423443333332532334365335245323423323356243445323524333423232345543453265444343354234433442323426433422344336344244442253533333533335333344342343334333453253233433525
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass337 : PLift (vtest5 706780224 256 4096 precision337 = true) := ⟨by decide +kernel⟩
private theorem block337 : Covers 706780224 708877376 :=
  covers_five 706780224 256 4096 precision337 (by decide) (by decide) pass337.down

private def precision338 : ℕ := 0x5544433333225452344326335624342243333352441342536223843453333534555423242334235334334343346332223233443324433433354634533353433233333435532342244335412333453221333332333553536325343233342534543662242352335627433234352332333333232243363445644264343232362255
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass338 : PLift (vtest5 708877376 256 4096 precision338 = true) := ⟨by decide +kernel⟩
private theorem block338 : Covers 708877376 710974528 :=
  covers_five 708877376 256 4096 precision338 (by decide) (by decide) pass338.down

private def precision339 : ℕ := 0x3234334433334354422553233433423433234433345232255242334333255433235232324226345323224325244344423553232333742323333544423432333522653333432224333342433443234435243532433332423343333323355363453333344232443333334634354333242344255532352322322343643237362273
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass339 : PLift (vtest5 710974528 256 4096 precision339 = true) := ⟨by decide +kernel⟩
private theorem block339 : Covers 710974528 713071680 :=
  covers_five 710974528 256 4096 precision339 (by decide) (by decide) pass339.down

private def precision340 : ℕ := 0x3222333342353335324342425323533343433233542343345422234324434423234333533535234343423624332323632432533232232343934433533332343333322263354333223333236524362334452433334434443332522233285327644244343323523343423323323235243474322423432422533734433333434242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass340 : PLift (vtest5 713071680 256 4096 precision340 = true) := ⟨by decide +kernel⟩
private theorem block340 : Covers 713071680 715168832 :=
  covers_five 713071680 256 4096 precision340 (by decide) (by decide) pass340.down

private def precision341 : ℕ := 0x2234334243243344334423333541223443323532463344343223433243253345342343346433333453452444433223544242423533324434523333243333234423233433335355324322345534522453243452342446224342443323354332433441323344435322333423233322338344364256334543546222525233233333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass341 : PLift (vtest5 715168832 256 4096 precision341 = true) := ⟨by decide +kernel⟩
private theorem block341 : Covers 715168832 717265984 :=
  covers_five 715168832 256 4096 precision341 (by decide) (by decide) pass341.down

private def precision342 : ℕ := 0x3332254432333333452335235442333333423442233232333243434342323243334422322332234373333333242233334324222435343234434143444724552235234222333434262353223334352224333432225333323344323443334734335363333333532352243324223426434353334323532334253533322223333443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass342 : PLift (vtest5 717265984 256 4096 precision342 = true) := ⟨by decide +kernel⟩
private theorem block342 : Covers 717265984 719363136 :=
  covers_five 717265984 256 4096 precision342 (by decide) (by decide) pass342.down

private def precision343 : ℕ := 0x2432343432233343243243432333523333442445333335222244333356333233242464223424443344444233443254333233644222234462329343224323444433223254444332122344243244352222237243326344333434332542423333233232345234325343354433543444352343345352234734372342324332433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass343 : PLift (vtest5 719363136 256 4096 precision343 = true) := ⟨by decide +kernel⟩
private theorem block343 : Covers 719363136 721460288 :=
  covers_five 719363136 256 4096 precision343 (by decide) (by decide) pass343.down

private def precision344 : ℕ := 0x3233243444325353344333533534255332234233333346343742452233232533333346242633246331525334323323333372423326135322233343423643242333634323334324634223234334233233524323334455353335322233544343336253233242323433343383233425233443323353332334374333644433323342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass344 : PLift (vtest5 721460288 256 4096 precision344 = true) := ⟨by decide +kernel⟩
private theorem block344 : Covers 721460288 723557440 :=
  covers_five 721460288 256 4096 precision344 (by decide) (by decide) pass344.down

private def precision345 : ℕ := 0x5444233433223136232332533235234325243243333425444344344323242253222254523344443445335425323533541433524422325432333534474544352433324342455522433332523332424235423434343335442234334333444373433222334744333133434432423132232532323222343443533342363225364333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass345 : PLift (vtest5 723557440 256 4096 precision345 = true) := ⟨by decide +kernel⟩
private theorem block345 : Covers 723557440 725654592 :=
  covers_five 723557440 256 4096 precision345 (by decide) (by decide) pass345.down

private def precision346 : ℕ := 0x2523333334633343344253536443423633233324332246432345333232333432333222225432632252354344233442433332333234244343342534321345533332335733233442244444344254213344333333342334234522535243543334333332324233225523234223246342424423343244332343344353423332532542
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass346 : PLift (vtest5 725654592 256 4096 precision346 = true) := ⟨by decide +kernel⟩
private theorem block346 : Covers 725654592 727751744 :=
  covers_five 725654592 256 4096 precision346 (by decide) (by decide) pass346.down

private def precision347 : ℕ := 0x3442241323243322233433323243254223443335333352233335335433343325243233344232735323344232352422443346244525423442424343732335423323342342543252564334322463534333232223443333266543374223246244362243336324432233324333344342353333334332344234337443225232344234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass347 : PLift (vtest5 727751744 256 4096 precision347 = true) := ⟨by decide +kernel⟩
private theorem block347 : Covers 727751744 729848896 :=
  covers_five 727751744 256 4096 precision347 (by decide) (by decide) pass347.down

private def precision348 : ℕ := 0x3324623353334434335324336643532342264333334432222243333434344314453232343742253353234322745343322325233432243353342523333233353342423434344235334346443333422443253535643543323322242334424234333324322243332433444273223333322332233433333222333343244553434432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass348 : PLift (vtest5 729848896 256 4096 precision348 = true) := ⟨by decide +kernel⟩
private theorem block348 : Covers 729848896 731946048 :=
  covers_five 729848896 256 4096 precision348 (by decide) (by decide) pass348.down

private def precision349 : ℕ := 0x233253343342336332423334343333446332232424643232333234333324735324223223332733433454322426343333743234332233232533244363324345323233326433342344232452432322333342343442322334421314534442382524d433234355344253345243332335552334333542443442434632343325224432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass349 : PLift (vtest5 731946048 256 4096 precision349 = true) := ⟨by decide +kernel⟩
private theorem block349 : Covers 731946048 734043200 :=
  covers_five 731946048 256 4096 precision349 (by decide) (by decide) pass349.down

private def precision350 : ℕ := 0x3233323443332464322343623443433352222252233453233446423443334452372324435224232444222522133422234324353343433434443544443553432324333325633242332324435433333734224233334223333444523252732433443343223354424332353423634334354223434535464344322533326335335243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass350 : PLift (vtest5 734043200 256 4096 precision350 = true) := ⟨by decide +kernel⟩
private theorem block350 : Covers 734043200 736140352 :=
  covers_five 734043200 256 4096 precision350 (by decide) (by decide) pass350.down

private def precision351 : ℕ := 0x4324533345436342434234243444334225537454243343323373332333333743333333432342346433243243532373343332543233333323333536422223234643234233343434434454244223432322434344353333333435232323344323543336223223543232323422363233722233233523322343424423242324422346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass351 : PLift (vtest5 736140352 256 4096 precision351 = true) := ⟨by decide +kernel⟩
private theorem block351 : Covers 736140352 738237504 :=
  covers_five 736140352 256 4096 precision351 (by decide) (by decide) pass351.down

private def precision352 : ℕ := 0x7322323434332442322333423445353343322424322544333433334623523442344434453333434542336272542342453232343323444325243333335434234343334222253335544333244222333233344233545235443485243433323224346332633232224334342242342333322345432434432242544433244332235434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass352 : PLift (vtest5 738237504 256 4096 precision352 = true) := ⟨by decide +kernel⟩
private theorem block352 : Covers 738237504 740334656 :=
  covers_five 738237504 256 4096 precision352 (by decide) (by decide) pass352.down

private def precision353 : ℕ := 0x3353524333225231326236235443334232323723335423335333534234253423323242435232542236242222143242234622254332532553334732224333752275423332344343323442522537234224364433332335323443332232333743433323343223433444233344543333442343242322223343325343234473333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass353 : PLift (vtest5 740334656 256 4096 precision353 = true) := ⟨by decide +kernel⟩
private theorem block353 : Covers 740334656 742431808 :=
  covers_five 740334656 256 4096 precision353 (by decide) (by decide) pass353.down

private def precision354 : ℕ := 0x4322336333453233243333334442333464334443323223432564322323343332422322333233523235324434436243223233323444524444433232235333433323434243242334342222423332333343342426323331443524333323533432432253323244336333334722332733434334233232332435443313343423433332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass354 : PLift (vtest5 742431808 256 4096 precision354 = true) := ⟨by decide +kernel⟩
private theorem block354 : Covers 742431808 744528960 :=
  covers_five 742431808 256 4096 precision354 (by decide) (by decide) pass354.down

private def precision355 : ℕ := 0x2264522333542443236333342243333543426342426344233233223333224435434223334335334334434522643344334422522232223343548632345433233424242354257343223434245223532234452243534242333234333453333444453433633253523532433323254223343433222333543432334352426434442332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass355 : PLift (vtest5 744528960 256 4096 precision355 = true) := ⟨by decide +kernel⟩
private theorem block355 : Covers 744528960 746626112 :=
  covers_five 744528960 256 4096 precision355 (by decide) (by decide) pass355.down

private def precision356 : ℕ := 0x452424245454422354234333556222342323444442533243433333353437355423343338333232423232334243242435534442433244534432443444243432936423342423333343423443434324425263534332353353222232255423333a344425335424334344243423233233325353832353323422423223354332243322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass356 : PLift (vtest5 746626112 256 4096 precision356 = true) := ⟨by decide +kernel⟩
private theorem block356 : Covers 746626112 748723264 :=
  covers_five 746626112 256 4096 precision356 (by decide) (by decide) pass356.down

private def precision357 : ℕ := 0x2323352224233223342342322337342623322445324562332342263263234343333435335323343323353353644344732233332432224322347234342323644343333235433323342333342453342432323353245333333342324373354244334343334322424332443534333423643524422325322234244335342454333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass357 : PLift (vtest5 748723264 256 4096 precision357 = true) := ⟨by decide +kernel⟩
private theorem block357 : Covers 748723264 750820416 :=
  covers_five 748723264 256 4096 precision357 (by decide) (by decide) pass357.down

private def precision358 : ℕ := 0x3636833343324553343342222424532333323533332434442343223324234243633433442343225543438344434442634343333353444542334333433424233333222333243232222133353452245333323323232323532334432234233323332225322453453455362232423234243243422345313234333242243233343444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass358 : PLift (vtest5 750820416 256 4096 precision358 = true) := ⟨by decide +kernel⟩
private theorem block358 : Covers 750820416 752917568 :=
  covers_five 750820416 256 4096 precision358 (by decide) (by decide) pass358.down

private def precision359 : ℕ := 0x3244433234432435332433424233434463632233333335323334333332323345243347432342234343343264333233345322423233344423623433323234443324332333234332323234244335332243243242423233333524343333353332232362434544322234633324553342432434453442352352544422444234334324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass359 : PLift (vtest5 752917568 256 4096 precision359 = true) := ⟨by decide +kernel⟩
private theorem block359 : Covers 752917568 755014720 :=
  covers_five 752917568 256 4096 precision359 (by decide) (by decide) pass359.down

private def precision360 : ℕ := 0x3345443223433632422343443533453265834452322434325233344446323335334533333534323322443253323434454522232244234353332232233535353534322334345544334343323243543433443323353333244333223323433232236322223322434533633455434252534232333342224343234433422432333224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass360 : PLift (vtest5 755014720 256 4096 precision360 = true) := ⟨by decide +kernel⟩
private theorem block360 : Covers 755014720 757111872 :=
  covers_five 755014720 256 4096 precision360 (by decide) (by decide) pass360.down

private def precision361 : ℕ := 0x4533543322333535444553224332435343232333423434323343435333475333353335234243335424232333532232334244434261333333463324426422322542333233433622353232422222255323542343344633444433434353325343334332323246235432234333333323424422434362345223354242433534332443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass361 : PLift (vtest5 757111872 256 4096 precision361 = true) := ⟨by decide +kernel⟩
private theorem block361 : Covers 757111872 759209024 :=
  covers_five 757111872 256 4096 precision361 (by decide) (by decide) pass361.down

private def precision362 : ℕ := 0x5323332234332443545444433352342323322423434442224334822336322326343341333323332544433524334242462434424334323332633332342422233232423333423336342342323345733435335443343323232333334433433431253435333644432334442223263353455432233434433432343424233334533436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass362 : PLift (vtest5 759209024 256 4096 precision362 = true) := ⟨by decide +kernel⟩
private theorem block362 : Covers 759209024 761306176 :=
  covers_five 759209024 256 4096 precision362 (by decide) (by decide) pass362.down

private def precision363 : ℕ := 0x3333323453242253352253334323436444445342344333444423354343343432324443233244333344333332233352342333342433333445343342633236444433244444233542343324123432353442352224336452323323643332433323323345334555233232532423424322532245225364342354423236424533245333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass363 : PLift (vtest5 761306176 256 4096 precision363 = true) := ⟨by decide +kernel⟩
private theorem block363 : Covers 761306176 763403328 :=
  covers_five 761306176 256 4096 precision363 (by decide) (by decide) pass363.down

private def precision364 : ℕ := 0x4353444224432443445443475433432423332232542344444433629433422222122233422224344323437323333432344434334434334334383224324244322332432242513337443234335333324333532423243523422224243434433312334422334433333444434523436343333333425243233532433453433343331353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass364 : PLift (vtest5 763403328 256 4096 precision364 = true) := ⟨by decide +kernel⟩
private theorem block364 : Covers 763403328 765500480 :=
  covers_five 763403328 256 4096 precision364 (by decide) (by decide) pass364.down

private def precision365 : ℕ := 0x3433225344323533333235224233345326243223463532345336544365331232333424224233525533645344432222432444234343346324344334323342332444423233453554463235343342323223234243334433333433352343423345324243234443333422243473524324343232333422332233734323446143233352
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass365 : PLift (vtest5 765500480 256 4096 precision365 = true) := ⟨by decide +kernel⟩
private theorem block365 : Covers 765500480 767597632 :=
  covers_five 765500480 256 4096 precision365 (by decide) (by decide) pass365.down

private def precision366 : ℕ := 0x3443253423443523435354224253533233346422242325323245232423224233231333232342433233453324334434234345324254332333433432322263325432323244242431354424453234235433233352344242422334422333332343254542342254832253422425354333346423262244325253334342624312243343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass366 : PLift (vtest5 767597632 256 4096 precision366 = true) := ⟨by decide +kernel⟩
private theorem block366 : Covers 767597632 769694784 :=
  covers_five 767597632 256 4096 precision366 (by decide) (by decide) pass366.down

private def precision367 : ℕ := 0x4353354323343333634243332333443533235422533543233433333225324332433323343242333324333133534335343233243323232354224333353533223332322423354434433326433433263544334354234233243233323442322343364442444534353334336234363523233322233264245246355233234234425335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass367 : PLift (vtest5 769694784 256 4096 precision367 = true) := ⟨by decide +kernel⟩
private theorem block367 : Covers 769694784 771791936 :=
  covers_five 769694784 256 4096 precision367 (by decide) (by decide) pass367.down

private def precision368 : ℕ := 0x3433333432732333623233333225523263422324422435322333355433523233233333455352232223455342634236325332343533234234225232224432424344342353223342324463443333323323434234323243344353322453432523433253333534343324542323382324562233333334444435233333243423353534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass368 : PLift (vtest5 771791936 256 4096 precision368 = true) := ⟨by decide +kernel⟩
private theorem block368 : Covers 771791936 773889088 :=
  covers_five 771791936 256 4096 precision368 (by decide) (by decide) pass368.down

private def precision369 : ℕ := 0x2442243133343443323722346343454124224342334224522543433244233344533334533433431433352534335234222435433323334534534223334253323327244352333222532322345343263342433243433322332234323426222642332324665223333343232434223345333233334343353243334334223325234232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass369 : PLift (vtest5 773889088 256 4096 precision369 = true) := ⟨by decide +kernel⟩
private theorem block369 : Covers 773889088 775986240 :=
  covers_five 773889088 256 4096 precision369 (by decide) (by decide) pass369.down

private def precision370 : ℕ := 0x3342444364333553345543442425233434333524533333254444345433484643334544332343235442444234325445332334643332462533343334345333432323424332344432358333344334344425343313433234333543363344352324436334342234334322433337232232333334243235425332333642327342233434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass370 : PLift (vtest5 775986240 256 4096 precision370 = true) := ⟨by decide +kernel⟩
private theorem block370 : Covers 775986240 778083392 :=
  covers_five 775986240 256 4096 precision370 (by decide) (by decide) pass370.down

private def precision371 : ℕ := 0x5343433442332233342333253274334432332232243423533235352443432233334a33243324333223433334363444324235333442342333243443433433523437242323334244446436242232455442443434533323333332423343424223235423224323232342352334353223342324423342342332542444233343353433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass371 : PLift (vtest5 778083392 256 4096 precision371 = true) := ⟨by decide +kernel⟩
private theorem block371 : Covers 778083392 780180544 :=
  covers_five 778083392 256 4096 precision371 (by decide) (by decide) pass371.down

private def precision372 : ℕ := 0x4434343343533333344432434532432443363434455325242333323642425327442446422132433332333534444523442234546333244425363233224334334542334644273432553234324423353325525458243233345423364322433232433423343233483342323434632432254332322453344323434445344425222235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass372 : PLift (vtest5 780180544 256 4096 precision372 = true) := ⟨by decide +kernel⟩
private theorem block372 : Covers 780180544 782277696 :=
  covers_five 780180544 256 4096 precision372 (by decide) (by decide) pass372.down

private def precision373 : ℕ := 0x3343444323433332344443224323333555442342434422343533333232353355624328455327254333334344445333252553322433255233334334233337244232422343234354333333344232344425234733322345443225224323653238233333354342443363335222423444263445342323432333333333343533452432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass373 : PLift (vtest5 782277696 256 4096 precision373 = true) := ⟨by decide +kernel⟩
private theorem block373 : Covers 782277696 784374848 :=
  covers_five 782277696 256 4096 precision373 (by decide) (by decide) pass373.down

private def precision374 : ℕ := 0x5333423432432442343333633332644335244234334433333434534335344323354233223233243532423642335232252324643423354323442334343233343344333323343263353323443432352443344335243253232233435344333344342332535323434434324324432553442322342332224644343434433543334422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass374 : PLift (vtest5 784374848 256 4096 precision374 = true) := ⟨by decide +kernel⟩
private theorem block374 : Covers 784374848 786472000 :=
  covers_five 784374848 256 4096 precision374 (by decide) (by decide) pass374.down

private def precision375 : ℕ := 0x2363393323133224222233364223433443366436247243345332234433223243552326342242323343333633332443433324233545623336332326432222232323334333533332222383334343425524332573433322435534322226433333323338224334254332347563354534345224433343424432323423345342454354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass375 : PLift (vtest5 786472000 256 4096 precision375 = true) := ⟨by decide +kernel⟩
private theorem block375 : Covers 786472000 788569152 :=
  covers_five 786472000 256 4096 precision375 (by decide) (by decide) pass375.down

private def precision376 : ℕ := 0x2262134536233424333233442343245254437443342423233222553234362246353235325323354243433452323527523224344323322623433222433244243364433463535333132344234335323243233322233234335443523323433322434223365243243434633232322352224362333452333433322444233332335333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass376 : PLift (vtest5 788569152 256 4096 precision376 = true) := ⟨by decide +kernel⟩
private theorem block376 : Covers 788569152 790666304 :=
  covers_five 788569152 256 4096 precision376 (by decide) (by decide) pass376.down

private def precision377 : ℕ := 0x3345263234442413433327423437232333443433243233543235554253333343224333243252532224333232332444323352233243444423343323442433323332344243333343423453522461344742425333233234344243242465425334232244635453424332524333314335233342235233436344244332433334433432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass377 : PLift (vtest5 790666304 256 4096 precision377 = true) := ⟨by decide +kernel⟩
private theorem block377 : Covers 790666304 792763456 :=
  covers_five 790666304 256 4096 precision377 (by decide) (by decide) pass377.down

private def precision378 : ℕ := 0x2343344332443443233334334223434333434532235364352362323324432243527436232233533445333243433432434333434335342335453242423244534533333434343622443644232235327243442433326323333333322343332223423433233542333553432524334335342245623533334423333335433332545323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass378 : PLift (vtest5 792763456 256 4096 precision378 = true) := ⟨by decide +kernel⟩
private theorem block378 : Covers 792763456 794860608 :=
  covers_five 792763456 256 4096 precision378 (by decide) (by decide) pass378.down

private def precision379 : ℕ := 0x4245435333443333224343313323334433535433533332333342323333233324333242333325333344443222443342524244232243352343233344224233434343235433332354333443334422233423234353437234224242224254545533334234244232342343243532448355435463443224323424233433432322345433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass379 : PLift (vtest5 794860608 256 4096 precision379 = true) := ⟨by decide +kernel⟩
private theorem block379 : Covers 794860608 796957760 :=
  covers_five 794860608 256 4096 precision379 (by decide) (by decide) pass379.down

private def precision380 : ℕ := 0x2224542233332423433534333333233544333233543334262434332633442324225335465232232331533244434543233333323233343332232536333222433342234243334753445442242743332555433333333343342232333223243334323344423443234433343345422352354253343233353445232444332232252233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass380 : PLift (vtest5 796957760 256 4096 precision380 = true) := ⟨by decide +kernel⟩
private theorem block380 : Covers 796957760 799054912 :=
  covers_five 796957760 256 4096 precision380 (by decide) (by decide) pass380.down

private def precision381 : ℕ := 0x2554535242324233335233452233333425252326343242327353432234273243435322254335434435234243324333274343436344243335422244234344434423243342432242221436334444245233432422242245454254257244432233342552342423433423644233353522242247332343333232436442353322323323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass381 : PLift (vtest5 799054912 256 4096 precision381 = true) := ⟨by decide +kernel⟩
private theorem block381 : Covers 799054912 801152064 :=
  covers_five 799054912 256 4096 precision381 (by decide) (by decide) pass381.down

private def precision382 : ℕ := 0x4264325343344334436542323533244363323322225332322642334343353433332324322354232743423333244323436433735533424454233243232333543433353223362223534363622263356355333323333332533553232433424443334443544533344342324233333535232324354363553434444361432432353333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass382 : PLift (vtest5 801152064 256 4096 precision382 = true) := ⟨by decide +kernel⟩
private theorem block382 : Covers 801152064 803249216 :=
  covers_five 801152064 256 4096 precision382 (by decide) (by decide) pass382.down

private def precision383 : ℕ := 0x5323343352345524144524324432425623444352233343323323434232433423443422434433553233235434224434234236532243433334423433282436433343334233433353324223233326434243232222332433342223232234322223522823332342433535543234223344244434554445333344534412552347424433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass383 : PLift (vtest5 803249216 256 4096 precision383 = true) := ⟨by decide +kernel⟩
private theorem block383 : Covers 803249216 805346368 :=
  covers_five 803249216 256 4096 precision383 (by decide) (by decide) pass383.down

private def precision384 : ℕ := 0x3323354344224242233233445332223444234434452432333323353343232422545332532233343353334423253442343333344224334233334223424454233242435223332323332225335323625237323222433532342423433333322232324333324223343333233335333243324225263425244424334223343343333253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass384 : PLift (vtest5 805346368 256 4096 precision384 = true) := ⟨by decide +kernel⟩
private theorem block384 : Covers 805346368 807443520 :=
  covers_five 805346368 256 4096 precision384 (by decide) (by decide) pass384.down

private def precision385 : ℕ := 0x5423524242433334344353334424433533452443433543332422323534354223434333334223432133233334343433233332343332333232122333333423334335225243334433335224443234224454452233333433443255373242253324344335222222434423424232422326234223343343233334343243333455322323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass385 : PLift (vtest5 807443520 256 4096 precision385 = true) := ⟨by decide +kernel⟩
private theorem block385 : Covers 807443520 809540672 :=
  covers_five 807443520 256 4096 precision385 (by decide) (by decide) pass385.down

private def precision386 : ℕ := 0x4334223345332323334132353443432635243332213423453326432434315363536433323426442322343443325323444342433433635432226633322433233235533325332533533234322244434533332323325324653344223332434233433334334232234433333343424233225455444333243533424323433353245443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass386 : PLift (vtest5 809540672 256 4096 precision386 = true) := ⟨by decide +kernel⟩
private theorem block386 : Covers 809540672 811637824 :=
  covers_five 809540672 256 4096 precision386 (by decide) (by decide) pass386.down

private def precision387 : ℕ := 0x2425232234422525243443533453332434423332443232335234432234323425442235425244323353332333234232342234233233413234233363226213552443334235345554323534322523533333362324334443233444433343533542434244344434432325233334322443223432243435333232434332233333425332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass387 : PLift (vtest5 811637824 256 4096 precision387 = true) := ⟨by decide +kernel⟩
private theorem block387 : Covers 811637824 813734976 :=
  covers_five 811637824 256 4096 precision387 (by decide) (by decide) pass387.down

private def precision388 : ℕ := 0x2334332342322332454323323647242333464334433243343334443443424443223232425233433244335422243223323554242334225234444333335534233533443333374333331233445252324344532433433334533223232223263454334335423244443242423625536424232234354332245333243334554333233224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass388 : PLift (vtest5 813734976 256 4096 precision388 = true) := ⟨by decide +kernel⟩
private theorem block388 : Covers 813734976 815832128 :=
  covers_five 813734976 256 4096 precision388 (by decide) (by decide) pass388.down

private def precision389 : ℕ := 0x3343334226223443453444335332342432232352352433423223334234313544233333434333443333422234345324423542253333342333224254355345333333435315443443353332353433523343444243442332332233343334323344324354344323333332423322443233333323322244532344237353552434343332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass389 : PLift (vtest5 815832128 256 4096 precision389 = true) := ⟨by decide +kernel⟩
private theorem block389 : Covers 815832128 817929280 :=
  covers_five 815832128 256 4096 precision389 (by decide) (by decide) pass389.down

private def precision390 : ℕ := 0x4232433435523343243343342432534335225325554334323242462336432333442542363322333343342344434332333473262642242333333223434344433233434342833333424223533332432323323423442335343233534632464234233333334243364443333334234632333426233234333722335334345353344325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass390 : PLift (vtest5 817929280 256 4096 precision390 = true) := ⟨by decide +kernel⟩
private theorem block390 : Covers 817929280 820026432 :=
  covers_five 817929280 256 4096 precision390 (by decide) (by decide) pass390.down

private def precision391 : ℕ := 0x3134333223333433263233332334224423222424423323254432223552323443235344322233352323442532332442223334237333244322433342324333233323534334343382252253434334244537453333733233322523244433334452243232543333423333333445325463433333223532246233434332432323333356
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass391 : PLift (vtest5 820026432 256 4096 precision391 = true) := ⟨by decide +kernel⟩
private theorem block391 : Covers 820026432 822123584 :=
  covers_five 820026432 256 4096 precision391 (by decide) (by decide) pass391.down

private def precision392 : ℕ := 0x3333353233334334332333423135235523732333345333433422242343322336233433325434353223233324433243443633332222323643343533243244533338333433323743224532323332333333244224343544353232333353233423223442544323453342243334354342333332433224334522342432333422333423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass392 : PLift (vtest5 822123584 256 4096 precision392 = true) := ⟨by decide +kernel⟩
private theorem block392 : Covers 822123584 824220736 :=
  covers_five 822123584 256 4096 precision392 (by decide) (by decide) pass392.down

private def precision393 : ℕ := 0x2433343342242333324234323253243433534433423232533532533345324334243523232324333232522233323332333544234233336344224376444543442363323232334333335433432323443553334244231544233333223322343344445343333522233333334342243321324243522332242333343333234342426223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass393 : PLift (vtest5 824220736 256 4096 precision393 = true) := ⟨by decide +kernel⟩
private theorem block393 : Covers 824220736 826317888 :=
  covers_five 824220736 256 4096 precision393 (by decide) (by decide) pass393.down

private def precision394 : ℕ := 0x3342333323342452224223223352543465423236332364333333342332553432424322532334343223422453233234323433334343643632244353333322343434332332433343323315332223232232232234525432443535223432343364335323233323423532433435525343234466423334352436352252343323232423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass394 : PLift (vtest5 826317888 256 4096 precision394 = true) := ⟨by decide +kernel⟩
private theorem block394 : Covers 826317888 828415040 :=
  covers_five 826317888 256 4096 precision394 (by decide) (by decide) pass394.down

private def precision395 : ℕ := 0x3324322223334323334342354254634243233423353233323336223322333345324234433234233433333234332242553242333324232445565742243345334434243334362572433447343533443333334333332432443322435432444343324246353323442432233354222432443234325323344234435623332345442335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass395 : PLift (vtest5 828415040 256 4096 precision395 = true) := ⟨by decide +kernel⟩
private theorem block395 : Covers 828415040 830512192 :=
  covers_five 828415040 256 4096 precision395 (by decide) (by decide) pass395.down

private def precision396 : ℕ := 0x3444323332444322333434332433434334233242224234343624333934352243333923434344252443332333352336242243443342563334333254333426233332332453224643234333236535333542636332454334233345443442334323275464423254534432533534432224323322132243353343433334532342226334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass396 : PLift (vtest5 830512192 256 4096 precision396 = true) := ⟨by decide +kernel⟩
private theorem block396 : Covers 830512192 832609344 :=
  covers_five 830512192 256 4096 precision396 (by decide) (by decide) pass396.down

private def precision397 : ℕ := 0x3343334323323235235244233342234332335155314272423243335224333434351243222532342443433443334435434324323264634535334333326333332352854232734633223343533223422443434224353432322434344332223232526225324452324333323245533324233323343323334344333344333423424313
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass397 : PLift (vtest5 832609344 256 4096 precision397 = true) := ⟨by decide +kernel⟩
private theorem block397 : Covers 832609344 834706496 :=
  covers_five 832609344 256 4096 precision397 (by decide) (by decide) pass397.down

private def precision398 : ℕ := 0x3422533543342244423333323321345334325433354233444234332322433354533333433224323423323323332434333444344523643333323334633335333332453423222432242433423342622644454322333324324353333622242234344254233625233332632233343333324333444225333222444323323342322533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass398 : PLift (vtest5 834706496 256 4096 precision398 = true) := ⟨by decide +kernel⟩
private theorem block398 : Covers 834706496 836803648 :=
  covers_five 834706496 256 4096 precision398 (by decide) (by decide) pass398.down

private def precision399 : ℕ := 0x4322334322433324333434344332436223453333533434232353323334224272453334232233363333333232542333443532244333425344433433242534633333531433345222262433372243434232533325433433353443443454434233359342423334222526236345324342224332424242322232343353535333322434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass399 : PLift (vtest5 836803648 256 4096 precision399 = true) := ⟨by decide +kernel⟩
private theorem block399 : Covers 836803648 838900800 :=
  covers_five 836803648 256 4096 precision399 (by decide) (by decide) pass399.down

private def precision400 : ℕ := 0x3224333223333432632333332323442243344332333443344333333332534434532233332233423232332542332423335423433533333632228333344433343433432532353242322432444534434344333225343334452323324453354332224432332333236342422324344322352333653343415323332323343233323322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass400 : PLift (vtest5 838900800 256 4096 precision400 = true) := ⟨by decide +kernel⟩
private theorem block400 : Covers 838900800 840997952 :=
  covers_five 838900800 256 4096 precision400 (by decide) (by decide) pass400.down

private def precision401 : ℕ := 0x3523233234323333233135323423324233432323353533435622343463334332323222332333343222435352336232344333534333433342323532522233322423343534332325242452333233333223434443333435243333432333853324343324344323324433255634242243354433434623533333233433333423434333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass401 : PLift (vtest5 840997952 256 4096 precision401 = true) := ⟨by decide +kernel⟩
private theorem block401 : Covers 840997952 843095104 :=
  covers_five 840997952 256 4096 precision401 (by decide) (by decide) pass401.down

private def precision402 : ℕ := 0x3223344432342533222233332243222243343426234336523333234335233235342343222322425322334233332234423532223332332332343423353533422345343344352435233233333343242433334335444322333332235543343443325322345543333555533333443326363462335335345343434334393353544534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass402 : PLift (vtest5 843095104 256 4096 precision402 = true) := ⟨by decide +kernel⟩
private theorem block402 : Covers 843095104 845192256 :=
  covers_five 843095104 256 4096 precision402 (by decide) (by decide) pass402.down

private def precision403 : ℕ := 0x4324326243434323325434343533434422523433534244253223322253441424538334433346222335335526263232352444433523435554433323343443332334434423332353433442224332344333434336444445342444322432425442443434333453324224333344554333233543572343345424435533334334443344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass403 : PLift (vtest5 845192256 256 4096 precision403 = true) := ⟨by decide +kernel⟩
private theorem block403 : Covers 845192256 847289408 :=
  covers_five 845192256 256 4096 precision403 (by decide) (by decide) pass403.down

private def precision404 : ℕ := 0x4342332562332345234334422242343372423433333432332333233352232335254322433422333434353535336343232333424323333253333243232432224432333333333343337333444323444243222323333334732423524344243232242433435252335223333323523324535353333362643334243223553243433224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass404 : PLift (vtest5 847289408 256 4096 precision404 = true) := ⟨by decide +kernel⟩
private theorem block404 : Covers 847289408 849386560 :=
  covers_five 847289408 256 4096 precision404 (by decide) (by decide) pass404.down

private def precision405 : ℕ := 0x6433353224334423134434352334433334233243433352323243444542233343434234333433323334433533233273242223323224522643542323234355233234232634434324523356423353333332654263342324353224235232335323354233442434444233533453232223325253435233233433364344444333334433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass405 : PLift (vtest5 849386560 256 4096 precision405 = true) := ⟨by decide +kernel⟩
private theorem block405 : Covers 849386560 851483712 :=
  covers_five 849386560 256 4096 precision405 (by decide) (by decide) pass405.down

private def precision406 : ℕ := 0x4333234525334534346222232535442332224322335522324424223343324344323234352434353342242234835324343232532233244436334336332422334434234663353333534621232433434533653332334524223343424442425244453446543435322332423632245442332422323753445233234234233323344333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass406 : PLift (vtest5 851483712 256 4096 precision406 = true) := ⟨by decide +kernel⟩
private theorem block406 : Covers 851483712 853580864 :=
  covers_five 851483712 256 4096 precision406 (by decide) (by decide) pass406.down

private def precision407 : ℕ := 0x2433466336233532534345453344333423744333322242333384324532245523442343253443233533423343523337354454253344345432344423223335442433443333315325332234433333332344634233823253233334254363432326234432333534533542434334443542244324323333335522442322335333332452
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass407 : PLift (vtest5 853580864 256 4096 precision407 = true) := ⟨by decide +kernel⟩
private theorem block407 : Covers 853580864 855678016 :=
  covers_five 853580864 256 4096 precision407 (by decide) (by decide) pass407.down

private def precision408 : ℕ := 0x4433333333323334744634442253423223234332352232333335432237243255333242533354343544342223355224242345335364222454223534335444344443435233343333353234353232334253233344433334332443223313352223434443222222434633523424563223264443624332335234232243235523233424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass408 : PLift (vtest5 855678016 256 4096 precision408 = true) := ⟨by decide +kernel⟩
private theorem block408 : Covers 855678016 857775168 :=
  covers_five 855678016 256 4096 precision408 (by decide) (by decide) pass408.down

private def precision409 : ℕ := 0x4444332323232433353342334232354123422332463343342233423435333633343344224352533326332334325234435443322523333643373343532223242352243232353553233435443357225255343234425253333443564242323335333553345443445324332332454443633334453324234437235243232323335213
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass409 : PLift (vtest5 857775168 256 4096 precision409 = true) := ⟨by decide +kernel⟩
private theorem block409 : Covers 857775168 859872320 :=
  covers_five 857775168 256 4096 precision409 (by decide) (by decide) pass409.down

private def precision410 : ℕ := 0x3433444244323342553445243432334434334354534343423533323243424422834552264433244352623333344334243344343223322224432233332343342243224233433234444442333334424332245523322422433332333346222354442244435221245432246435334545344332344434326433352432423433445433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass410 : PLift (vtest5 859872320 256 4096 precision410 = true) := ⟨by decide +kernel⟩
private theorem block410 : Covers 859872320 861969472 :=
  covers_five 859872320 256 4096 precision410 (by decide) (by decide) pass410.down

private def precision411 : ℕ := 0x2236223233353222722535252344442244323344223323343833432444533342244424322233253233334434332344333242363222662224532342435333353333334432444334432342332233322443743332443554333534232322224423434343343532263435334225323443353323364533643443344253324322344332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass411 : PLift (vtest5 861969472 256 4096 precision411 = true) := ⟨by decide +kernel⟩
private theorem block411 : Covers 861969472 864066624 :=
  covers_five 861969472 256 4096 precision411 (by decide) (by decide) pass411.down

private def precision412 : ℕ := 0x3323523555333342312433444335333325363434234423442335333433443224533433333224433444322224232254342333433464333343323543523423434233343432424343423364334543243432434334328333442234343244343433332342233245434333434333333324333333325223562342333342444222334423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass412 : PLift (vtest5 864066624 256 4096 precision412 = true) := ⟨by decide +kernel⟩
private theorem block412 : Covers 864066624 866163776 :=
  covers_five 864066624 256 4096 precision412 (by decide) (by decide) pass412.down

private def precision413 : ℕ := 0x33342333333332324335324534344435453333324332352352224423334354732325222333424332353234535263424223332224435223644432443522223433233334144434325433434533245433334224525443334223332633533a2444332232333333433432443364322533333253334343245423322433433332455442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass413 : PLift (vtest5 866163776 256 4096 precision413 = true) := ⟨by decide +kernel⟩
private theorem block413 : Covers 866163776 868260928 :=
  covers_five 866163776 256 4096 precision413 (by decide) (by decide) pass413.down

private def precision414 : ℕ := 0x3252533443334334433432233423444345342323344442333333643333343225343222274433432443453534333232334243332523263333323323332455225334244434324652343342534447445234233233223532342233333436333333443744247243352423333335333532434634544532253522242523633233284434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass414 : PLift (vtest5 868260928 256 4096 precision414 = true) := ⟨by decide +kernel⟩
private theorem block414 : Covers 868260928 870358080 :=
  covers_five 868260928 256 4096 precision414 (by decide) (by decide) pass414.down

private def precision415 : ℕ := 0x44424223232223661333323455358322423a3332343126333243333353263443363323244537433432422224432523354342435233423424346432444325422235333422323323325332433425352242223352336434353533444443242224522233334444323434442322332534333322333332344444423343333433415344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass415 : PLift (vtest5 870358080 256 4096 precision415 = true) := ⟨by decide +kernel⟩
private theorem block415 : Covers 870358080 872455232 :=
  covers_five 870358080 256 4096 precision415 (by decide) (by decide) pass415.down

private def precision416 : ℕ := 0x2324234344432323224223343343323643334224354523432364433245432444423332433352345443343344242332534325334533464234433225252334343344423244334322232335332363332233333343244435424233524222322443324334232322433333232423233233244424333333233355233325323344332432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass416 : PLift (vtest5 872455232 256 4096 precision416 = true) := ⟨by decide +kernel⟩
private theorem block416 : Covers 872455232 874552384 :=
  covers_five 872455232 256 4096 precision416 (by decide) (by decide) pass416.down

private def precision417 : ℕ := 0x2333433254454653323323552223343363335334134632423433233223223423632433343225326232523234352342344343333343333434332323433333333443423324223243312233225433334233333422352365433233453233443243442323452321444252344532443253423323343432443442244353453453344333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass417 : PLift (vtest5 874552384 256 4096 precision417 = true) := ⟨by decide +kernel⟩
private theorem block417 : Covers 874552384 876649536 :=
  covers_five 874552384 256 4096 precision417 (by decide) (by decide) pass417.down

private def precision418 : ℕ := 0x3343442436223333333343222622224323224353233332322323742233532433423324234424435333423246333322333333224334343442333423333234533334225332324236352343353434235323332233534233325333253434533233424553336224362243424243333324333332323342342235334343423334333337
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass418 : PLift (vtest5 876649536 256 4096 precision418 = true) := ⟨by decide +kernel⟩
private theorem block418 : Covers 876649536 878746688 :=
  covers_five 876649536 256 4096 precision418 (by decide) (by decide) pass418.down

private def precision419 : ℕ := 0x2433334322244434323333423522333444353334353332352334423233333533264242223344352233412313435346233523433433235344424456323323334623425342332433332352522335533233324233354242343342244333233222643523223344453342344444343334326445334333323263434365322423324433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass419 : PLift (vtest5 878746688 256 4096 precision419 = true) := ⟨by decide +kernel⟩
private theorem block419 : Covers 878746688 880843840 :=
  covers_five 878746688 256 4096 precision419 (by decide) (by decide) pass419.down

private def precision420 : ℕ := 0x4323233336322452243544423533332346223354366323456134523235232433342244333383342334332323233133223434122373224365331263342343434432452342734432934243424444333313442433433633264542364323432563333363233333243235343333432433464444238643633233223432533343244334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass420 : PLift (vtest5 880843840 256 4096 precision420 = true) := ⟨by decide +kernel⟩
private theorem block420 : Covers 880843840 882940992 :=
  covers_five 880843840 256 4096 precision420 (by decide) (by decide) pass420.down

private def precision421 : ℕ := 0x3453233432433423434334525242335432362235325222233444544353234223522455335332542432453424233354532233322242543232643445334334232333322323622313422253453232432243533453322233322432222423333543233323443533212354343342332323432333324336343332233433433523334323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass421 : PLift (vtest5 882940992 256 4096 precision421 = true) := ⟨by decide +kernel⟩
private theorem block421 : Covers 882940992 885038144 :=
  covers_five 882940992 256 4096 precision421 (by decide) (by decide) pass421.down

private def precision422 : ℕ := 0x2434433344334223432224453233323333343323423334336433324355344323434362342334353523424334344622456453432273254523232234333245363335434324343442332412273333443345422443234354433543343343233424533443444234372343345423533432535523323355631324333555423333333452
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass422 : PLift (vtest5 885038144 256 4096 precision422 = true) := ⟨by decide +kernel⟩
private theorem block422 : Covers 885038144 887135296 :=
  covers_five 885038144 256 4096 precision422 (by decide) (by decide) pass422.down

private def precision423 : ℕ := 0x2324332523334338333342434254432323323432333423443533344222652434333423343223532322532244323352343343244357422442344333334342332336533324232424332532233222332333333333232325522324533323543254333432433425233432433332424342333523434552324632247344236223342433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass423 : PLift (vtest5 887135296 256 4096 precision423 = true) := ⟨by decide +kernel⟩
private theorem block423 : Covers 887135296 889232448 :=
  covers_five 887135296 256 4096 precision423 (by decide) (by decide) pass423.down

private def precision424 : ℕ := 0x4232335432562425342423432332323323235263343443233322323643375433333332342542334323224733554344333833353222322243352433333236444224243442333535333732442342233222232343333343633232433324334443633323432533333423332333334422234234434345332622333446553323233363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass424 : PLift (vtest5 889232448 256 4096 precision424 = true) := ⟨by decide +kernel⟩
private theorem block424 : Covers 889232448 891329600 :=
  covers_five 889232448 256 4096 precision424 (by decide) (by decide) pass424.down

private def precision425 : ℕ := 0x3434342434634473424442424434333333645633434324323544234333343444322323742544433423423333332323432343324442242234376442463224253233224333442343633333422223433542435433333442233333343233223332422342433343343324352234434233433435422423333233562444332322354334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass425 : PLift (vtest5 891329600 256 4096 precision425 = true) := ⟨by decide +kernel⟩
private theorem block425 : Covers 891329600 893426752 :=
  covers_five 891329600 256 4096 precision425 (by decide) (by decide) pass425.down

private def precision426 : ℕ := 0x2424322325442235343242243233334232224444344333243324332454262322343334443326223332274344343353323435363432332222322241224444226424645323232523322453333435335344433333244425644422334443424433234223443433323234333234433234343432332324423332733432424223333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass426 : PLift (vtest5 893426752 256 4096 precision426 = true) := ⟨by decide +kernel⟩
private theorem block426 : Covers 893426752 895523904 :=
  covers_five 893426752 256 4096 precision426 (by decide) (by decide) pass426.down

private def precision427 : ℕ := 0x3334433462352233544334433234343325423455534345343233322222524554336442224434343433333363533424333242422323533341453443433524234433235432433323233343312342223644343322532433334345243423324323336332453223432333435224333323243333523343423334322243433245232346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass427 : PLift (vtest5 895523904 256 4096 precision427 = true) := ⟨by decide +kernel⟩
private theorem block427 : Covers 895523904 897621056 :=
  covers_five 895523904 256 4096 precision427 (by decide) (by decide) pass427.down

private def precision428 : ℕ := 0x3333432332234448333443325244533232243445333333333634532444635222633443322732544422333324246445343334522645633242432521333342433334343332454233333333533343334324434442433245633334262334323333333332425534323644331323653324224132532334253323424443233323433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass428 : PLift (vtest5 897621056 256 4096 precision428 = true) := ⟨by decide +kernel⟩
private theorem block428 : Covers 897621056 899718208 :=
  covers_five 897621056 256 4096 precision428 (by decide) (by decide) pass428.down

private def precision429 : ℕ := 0x3263232432336342332235734352333253356333422233343322443343343332322252334433222222355444232323253324132343423342334323332423346346323143325375232422473332442223343542444442223434332434344532333434346332223265264233473432443333434432224432333223433233233542
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass429 : PLift (vtest5 899718208 256 4096 precision429 = true) := ⟨by decide +kernel⟩
private theorem block429 : Covers 899718208 901815360 :=
  covers_five 899718208 256 4096 precision429 (by decide) (by decide) pass429.down

private def precision430 : ℕ := 0x2333233443234423534434232343233343433355333254243354244324422214544243425342624433246333342332433344143334532424622432223233243332332242335352385425423224242343413423333242532443343254322423323354373243422232333532233334435434835233233423263333333232335323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass430 : PLift (vtest5 901815360 256 4096 precision430 = true) := ⟨by decide +kernel⟩
private theorem block430 : Covers 901815360 903912512 :=
  covers_five 901815360 256 4096 precision430 (by decide) (by decide) pass430.down

private def precision431 : ℕ := 0x4432335233252332343424442332334324353432336443343323324333344324244332323324222335441456333321633234323352245522325432434333334324222232533423222332222352732334323324442233723233332253336422255232336323633423332342455432333633332442432253523633232235263332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass431 : PLift (vtest5 903912512 256 4096 precision431 = true) := ⟨by decide +kernel⟩
private theorem block431 : Covers 903912512 906009664 :=
  covers_five 903912512 256 4096 precision431 (by decide) (by decide) pass431.down

private def precision432 : ℕ := 0x3326431523343413333444232434226432334343234332254543322325242262335335432135334333234524433632653543233453342233344442322333323342335423222543332332332231362443244642553345235434342366423323522433243524323354443232443433223334332425352533642333734633134423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass432 : PLift (vtest5 906009664 256 4096 precision432 = true) := ⟨by decide +kernel⟩
private theorem block432 : Covers 906009664 908106816 :=
  covers_five 906009664 256 4096 precision432 (by decide) (by decide) pass432.down

private def precision433 : ℕ := 0x2434543453634334522242443232344235324322532323434442323433232333643436432253357413332335322333332333222533452453232444453334324422222342235332234232442233442333436432323345223243333233253243443454333345344332332232443444334333324223445533432325363226343534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass433 : PLift (vtest5 908106816 256 4096 precision433 = true) := ⟨by decide +kernel⟩
private theorem block433 : Covers 908106816 910203968 :=
  covers_five 908106816 256 4096 precision433 (by decide) (by decide) pass433.down

private def precision434 : ℕ := 0x6533343444354322253432543335342244432533335323243335334245432433414343333332355233234442332333332253333332344233333235333332423322423343332433433332334323234422342424444323464433223353364333444336324424333334235333233246324334433533234322325543223324363342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass434 : PLift (vtest5 910203968 256 4096 precision434 = true) := ⟨by decide +kernel⟩
private theorem block434 : Covers 910203968 912301120 :=
  covers_five 910203968 256 4096 precision434 (by decide) (by decide) pass434.down

private def precision435 : ℕ := 0x4235233333323548343344423633253334444332444333352235552322332343443443343243333434543423443324332243343444423352422643345433353333334253423234253362344242422433333533553333336442323335225433433333233353223232222333443344544323232233752343243432521242223444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass435 : PLift (vtest5 912301120 256 4096 precision435 = true) := ⟨by decide +kernel⟩
private theorem block435 : Covers 912301120 914398272 :=
  covers_five 912301120 256 4096 precision435 (by decide) (by decide) pass435.down

private def precision436 : ℕ := 0x3332243324254334332333524335322242333332333533326333225432337223334424524633435534232324344356343323423234746253245523446434733433223343549533444333433244242442432333334534333433135333324543433333333333348465234234343334223352333242444242343423233333224332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass436 : PLift (vtest5 914398272 256 4096 precision436 = true) := ⟨by decide +kernel⟩
private theorem block436 : Covers 914398272 916495424 :=
  covers_five 914398272 256 4096 precision436 (by decide) (by decide) pass436.down

private def precision437 : ℕ := 0x45642343223322232325345334534434423642332343323324232323542244543242732234232532334334424443323533323243432442333432344333235653333343534323443333433745323353333334323564644322a3354244623352533233446433434333363235843246224344453254242536422443342554333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass437 : PLift (vtest5 916495424 256 4096 precision437 = true) := ⟨by decide +kernel⟩
private theorem block437 : Covers 916495424 918592576 :=
  covers_five 916495424 256 4096 precision437 (by decide) (by decide) pass437.down

private def precision438 : ℕ := 0x2133334223222322423344433343653223333443445245632234434343354223333325434232535432323334442235352223243253452433222342333422334443333233223433456443444352242423342363335456353433432344334342322233144645352352342452342335342324334333323333234544353553333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass438 : PLift (vtest5 918592576 256 4096 precision438 = true) := ⟨by decide +kernel⟩
private theorem block438 : Covers 918592576 920689728 :=
  covers_five 918592576 256 4096 precision438 (by decide) (by decide) pass438.down

private def precision439 : ℕ := 0x5344362332235343244223332224335323543424342233434333234534233432231223544324342624335443435322332536752445433544342533436313323437244272233534243344533433334432353242353534533223336324353333334424234233234342432343332223236435223332334333322223233444424443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass439 : PLift (vtest5 920689728 256 4096 precision439 = true) := ⟨by decide +kernel⟩
private theorem block439 : Covers 920689728 922786880 :=
  covers_five 920689728 256 4096 precision439 (by decide) (by decide) pass439.down

private def precision440 : ℕ := 0x4432343233243534424543352725223323244242435334333332143344322243434255323443433553326443542354243232224234332532352332254564343232333632333223233532a62644333223233433342423338353443334222334433533423324436864334222333232323233332243233322444354325327334423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass440 : PLift (vtest5 922786880 256 4096 precision440 = true) := ⟨by decide +kernel⟩
private theorem block440 : Covers 922786880 924884032 :=
  covers_five 922786880 256 4096 precision440 (by decide) (by decide) pass440.down

private def precision441 : ℕ := 0x2334332323465232334242433233333322233322432332233532223354322333533343334534244354342423544443462242533532334522433242343432336243322444542332453342363325645334232343342444232233333333442344324433422245234234355434523433625345632343333356222533232242533323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass441 : PLift (vtest5 924884032 256 4096 precision441 = true) := ⟨by decide +kernel⟩
private theorem block441 : Covers 924884032 926981184 :=
  covers_five 924884032 256 4096 precision441 (by decide) (by decide) pass441.down

private def precision442 : ℕ := 0x5223223443322333432322432254335333454233443342234313352334432434243344323353332452353344334533334263322333334253332542333223233223233333235532232232333332243322342332223434454533654242443262432325424233342332654434345333372353324333334454246454422242362435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass442 : PLift (vtest5 926981184 256 4096 precision442 = true) := ⟨by decide +kernel⟩
private theorem block442 : Covers 926981184 929078336 :=
  covers_five 926981184 256 4096 precision442 (by decide) (by decide) pass442.down

private def precision443 : ℕ := 0x5323232352342433543523344236343443326445233323434334456224434432423555343232334326344635432334433363353225332422422353544336223333364344342443224112349242432334342233323286623332243232343332453324233432244244463423443633324224344332432234235322333323423534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass443 : PLift (vtest5 929078336 256 4096 precision443 = true) := ⟨by decide +kernel⟩
private theorem block443 : Covers 929078336 931175488 :=
  covers_five 929078336 256 4096 precision443 (by decide) (by decide) pass443.down

private def precision444 : ℕ := 0x3222345423432355553433213534322343233533223232333634225334222323334433323433232443323223244453422433444332424233323323234363262335332342242233323333224423443232333733222433324344343442324232334333433352333233224445334344323243433243346333533333235422233434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass444 : PLift (vtest5 931175488 256 4096 precision444 = true) := ⟨by decide +kernel⟩
private theorem block444 : Covers 931175488 933272640 :=
  covers_five 931175488 256 4096 precision444 (by decide) (by decide) pass444.down

private def precision445 : ℕ := 0x3232313435433133555543333332445336232363335323234233443543232523222444433323232443322344332443353435324434333453334435233334233435544553232435353332344334334224533334253244332423344543353442343224435333333533323342442355234344442333442245434232324232252334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass445 : PLift (vtest5 933272640 256 4096 precision445 = true) := ⟨by decide +kernel⟩
private theorem block445 : Covers 933272640 935369792 :=
  covers_five 933272640 256 4096 precision445 (by decide) (by decide) pass445.down

private def precision446 : ℕ := 0x6432322412332223343333643314332433223433224532323243252224233345326534333522233342346444532322343233336422242322244224334644324233432322534333264534421352364523334334434543423443232333224542433832546223544332323345632424433323635532442243222533532343225334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass446 : PLift (vtest5 935369792 256 4096 precision446 = true) := ⟨by decide +kernel⟩
private theorem block446 : Covers 935369792 937466944 :=
  covers_five 935369792 256 4096 precision446 (by decide) (by decide) pass446.down

private def precision447 : ℕ := 0x2332333332226322523323434433434222433343333324244343534425323343252244432633323343322433243323344422535434525235652433234323333453332433253433352423234535335323632222236334232623534342732446323533323435234233332335352922333424443356242454235333421343235924
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass447 : PLift (vtest5 937466944 256 4096 precision447 = true) := ⟨by decide +kernel⟩
private theorem block447 : Covers 937466944 939564096 :=
  covers_five 937466944 256 4096 precision447 (by decide) (by decide) pass447.down

private def precision448 : ℕ := 0x3225335335362323434433332443335234523432335444432324335322342633344234453432223342243244334433323323445423332435332335334353322232433433433442233342473422333333323433332533432333332243233234654234442345533653434433235443322335234534353233223243433464343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass448 : PLift (vtest5 939564096 256 4096 precision448 = true) := ⟨by decide +kernel⟩
private theorem block448 : Covers 939564096 941661248 :=
  covers_five 939564096 256 4096 precision448 (by decide) (by decide) pass448.down

private def precision449 : ℕ := 0x2524343323333333233442544434423345435543544323254343323333236334333233552333344323534342333363333242434432353424433433433733463242233435443524242232444443333343325332422222244463334233234323331335354443343224352353453334434433223233433254343344343435342353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass449 : PLift (vtest5 941661248 256 4096 precision449 = true) := ⟨by decide +kernel⟩
private theorem block449 : Covers 941661248 943758400 :=
  covers_five 941661248 256 4096 precision449 (by decide) (by decide) pass449.down

private def precision450 : ℕ := 0x5333324334353432323333223533433434433454322333345433234344334433344345232333352233352373232245244243462353443224453533345433233322343332243443323442433543233335333235334366333435242233234322333342434524334363334333323533252242323352335433344244544523324343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass450 : PLift (vtest5 943758400 256 4096 precision450 = true) := ⟨by decide +kernel⟩
private theorem block450 : Covers 943758400 945855552 :=
  covers_five 943758400 256 4096 precision450 (by decide) (by decide) pass450.down

private def precision451 : ℕ := 0x4253223324423353334235343523243636333635332323323333332325523434644333232233223335522253242474343436424223325343454336223342326423433322433354333333634342444332324433744223336533333633444232553244644222343253933331333234424334443322334313453332324333333243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass451 : PLift (vtest5 945855552 256 4096 precision451 = true) := ⟨by decide +kernel⟩
private theorem block451 : Covers 945855552 947952704 :=
  covers_five 945855552 256 4096 precision451 (by decide) (by decide) pass451.down

private def precision452 : ℕ := 0x233a423354343432273323344243342233522254324443634344422323335442323322233324333253323233453232332483334232243342523233332342452333244334322233433354444232442324224223333343313235433232323324344532363455234435343333424653643423344243424423332333423334333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass452 : PLift (vtest5 947952704 256 4096 precision452 = true) := ⟨by decide +kernel⟩
private theorem block452 : Covers 947952704 950049856 :=
  covers_five 947952704 256 4096 precision452 (by decide) (by decide) pass452.down

private def precision453 : ℕ := 0x6334535623222442324243342242353562334434432333333224223242232354233223464443352343225243333333333833433433333543335224332323342356447333433443235332233323243333434333245344424333524342332342433332334232543234332332643335434322334543333433252653323422253233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass453 : PLift (vtest5 950049856 256 4096 precision453 = true) := ⟨by decide +kernel⟩
private theorem block453 : Covers 950049856 952147008 :=
  covers_five 950049856 256 4096 precision453 (by decide) (by decide) pass453.down

private def precision454 : ℕ := 0x3236345233432335356433363334343342332324422324246332422424334333323333342334423264253223225435332345442233457324233352433344442535333343344243444442334243333322322343432233332424333334224333234323332334324332533422442233432547333333352355332333233252323443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass454 : PLift (vtest5 952147008 256 4096 precision454 = true) := ⟨by decide +kernel⟩
private theorem block454 : Covers 952147008 954244160 :=
  covers_five 952147008 256 4096 precision454 (by decide) (by decide) pass454.down

private def precision455 : ℕ := 0x3325344243323343243342323334434333432332322434254433434342443462234222422434463442423233336233434333363334333332364343244323333323322363332534262334543345434324233462353433314632332443432263223325324522623333342333322442443322446334433342323335332244352542
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass455 : PLift (vtest5 954244160 256 4096 precision455 = true) := ⟨by decide +kernel⟩
private theorem block455 : Covers 954244160 956341312 :=
  covers_five 954244160 256 4096 precision455 (by decide) (by decide) pass455.down

private def precision456 : ℕ := 0x3434324333225433252332225322526233334335243433232332435334223442343523433233444244634434432123324233234323336332262233332634345546243333553343444333334335422632352343422432543324324653243333433434335535324455224423434323332432343363622233232353422325422234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass456 : PLift (vtest5 956341312 256 4096 precision456 = true) := ⟨by decide +kernel⟩
private theorem block456 : Covers 956341312 958438464 :=
  covers_five 956341312 256 4096 precision456 (by decide) (by decide) pass456.down

private def precision457 : ℕ := 0x2344334233233254252337254252523326252233343333343433332326452333342243234433333424223344443422353332433232433243426333333463232343344332323534245433323342242324433324432332434642324233525233332443733432375124242433353333342453434333544233334345233646334342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass457 : PLift (vtest5 958438464 256 4096 precision457 = true) := ⟨by decide +kernel⟩
private theorem block457 : Covers 958438464 960535616 :=
  covers_five 958438464 256 4096 precision457 (by decide) (by decide) pass457.down

private def precision458 : ℕ := 0x3334442224322423344222465355543233433433444443224326522343433453244333334233324321342364452434324233443543342242433346432333353354634243535633314343432324331333472432444445343443233373233443342323334332344333242322232433332323232336343343253343333343322322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass458 : PLift (vtest5 960535616 256 4096 precision458 = true) := ⟨by decide +kernel⟩
private theorem block458 : Covers 960535616 962632768 :=
  covers_five 960535616 256 4096 precision458 (by decide) (by decide) pass458.down

private def precision459 : ℕ := 0x4333244342243326344433333425434222344332345252434475425423543332323233354332343223334332334253234345723232334444523333753323332663334423423332242247542332323324232323443433322235332442322452333333337344443333424343233433223342243333444443543445334443333225
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass459 : PLift (vtest5 962632768 256 4096 precision459 = true) := ⟨by decide +kernel⟩
private theorem block459 : Covers 962632768 964729920 :=
  covers_five 962632768 256 4096 precision459 (by decide) (by decide) pass459.down

private def precision460 : ℕ := 0x3232443433332332334333233533443444252333333424432333336333434334244332353344333443352332433342333325322233226233323244436444333423244255343423544443333322454333246435232335444233233422543332332335332333234333542422432253233533333223222333333222333323334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass460 : PLift (vtest5 964729920 256 4096 precision460 = true) := ⟨by decide +kernel⟩
private theorem block460 : Covers 964729920 966827072 :=
  covers_five 964729920 256 4096 precision460 (by decide) (by decide) pass460.down

private def precision461 : ℕ := 0x4353436343333435244233334246532426533345433332244333224345234543434222532234334223236554223433333235342433234353323433343334233544224325322333323622329331232334433335623322542232352233724433332223344233343324234523572344334262222533143423424435332433823363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass461 : PLift (vtest5 966827072 256 4096 precision461 = true) := ⟨by decide +kernel⟩
private theorem block461 : Covers 966827072 968924224 :=
  covers_five 966827072 256 4096 precision461 (by decide) (by decide) pass461.down

private def precision462 : ℕ := 0x3924432532233332423342433336353353333332554283533242344335354622232335643332242333233233434225134343224223272435433472523234333338534553344323233224533332343323332343223243652744434632423425334343222423334435354444444424224623222232322323534345333334422432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass462 : PLift (vtest5 968924224 256 4096 precision462 = true) := ⟨by decide +kernel⟩
private theorem block462 : Covers 968924224 971021376 :=
  covers_five 968924224 256 4096 precision462 (by decide) (by decide) pass462.down

private def precision463 : ℕ := 0x4442223322324232255253334322322432362434134533434533722324333243243353342233433533325733244333525335434344234325334446523344533444343134343554433234544333333342433324432332443232243333432336532323254421346424244232655473323332322248323633436232453233423432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass463 : PLift (vtest5 971021376 256 4096 precision463 = true) := ⟨by decide +kernel⟩
private theorem block463 : Covers 971021376 973118528 :=
  covers_five 971021376 256 4096 precision463 (by decide) (by decide) pass463.down

private def precision464 : ℕ := 0x2333345523223522444544343553624242543333233235342243443342432432324232342423435243754433653233323535333632442233622264232363343346333246232334235744433334233233324442222222733333233442342435342334333534425334342342343753334323434633435432344432533433332233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass464 : PLift (vtest5 973118528 256 4096 precision464 = true) := ⟨by decide +kernel⟩
private theorem block464 : Covers 973118528 975215680 :=
  covers_five 973118528 256 4096 precision464 (by decide) (by decide) pass464.down

private def precision465 : ℕ := 0x2343343245343332443243232532433232333323424347444343333464523334263454322433332244332234534634343423223223433315453325433334333233452343423345444334332322442424313343433425435534343332223242432242533333244223332333334343545235434232322334243234244223633332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass465 : PLift (vtest5 975215680 256 4096 precision465 = true) := ⟨by decide +kernel⟩
private theorem block465 : Covers 975215680 977312832 :=
  covers_five 975215680 256 4096 precision465 (by decide) (by decide) pass465.down

private def precision466 : ℕ := 0x3444433333223432326234543445234333434422444224353344253333332344623354324535335322344453434543435423324244234344443333434333323443372424225342534445243463342342343333432324223224352623733343343224224472332253215433264422352236454223354332334722522432343642
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass466 : PLift (vtest5 977312832 256 4096 precision466 = true) := ⟨by decide +kernel⟩
private theorem block466 : Covers 977312832 979409984 :=
  covers_five 977312832 256 4096 precision466 (by decide) (by decide) pass466.down

private def precision467 : ℕ := 0x3433332423443542423235243354433324342332242332533432543323343235324533324435242333434345573344454343323243434222453333374533333344233474453533342333225313332424424423333432243763424244443342333333324424535333532353433533454342334355443232323225333533424422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass467 : PLift (vtest5 979409984 256 4096 precision467 = true) := ⟨by decide +kernel⟩
private theorem block467 : Covers 979409984 981507136 :=
  covers_five 979409984 256 4096 precision467 (by decide) (by decide) pass467.down

private def precision468 : ℕ := 0x2243443332533334255342333443344443322347323342434344323323333333536653332344544344433344443233223332336332333333233344333323653333232232442253523443534343333434335343534343353243226844352225134242432243433324643237643323434333432242352223333333453424233342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass468 : PLift (vtest5 981507136 256 4096 precision468 = true) := ⟨by decide +kernel⟩
private theorem block468 : Covers 981507136 983604288 :=
  covers_five 981507136 256 4096 precision468 (by decide) (by decide) pass468.down

private def precision469 : ℕ := 0x3244233333343352642332343532343443344522422342343222344422333232322331444434445133332324333223324224336432322343423342654447333432332324434332343222134332243242324334325243335433224243224433332434232434334243333333333333423225242332235322322435433443242224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass469 : PLift (vtest5 983604288 256 4096 precision469 = true) := ⟨by decide +kernel⟩
private theorem block469 : Covers 983604288 985701440 :=
  covers_five 983604288 256 4096 precision469 (by decide) (by decide) pass469.down

private def precision470 : ℕ := 0x4334422233343374243233525234232234334444322423432323444333332344435333223333342523368123333433365333434523422353332343332433443334232443432532235443433453435353532433323432422232362337322233435342333323335423333333223243444443534553433536334544433532634334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass470 : PLift (vtest5 985701440 256 4096 precision470 = true) := ⟨by decide +kernel⟩
private theorem block470 : Covers 985701440 987798592 :=
  covers_five 985701440 256 4096 precision470 (by decide) (by decide) pass470.down

private def precision471 : ℕ := 0x4435444424233533243635424464325342223223333633343434354224233444333323234324343223425338334223534542235233423324333433322533235432524334342333234424833433255433223243333454222422244332334324342322244443353233433233424325363633244332342332433353434432424432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass471 : PLift (vtest5 987798592 256 4096 precision471 = true) := ⟨by decide +kernel⟩
private theorem block471 : Covers 987798592 989895744 :=
  covers_five 987798592 256 4096 precision471 (by decide) (by decide) pass471.down

private def precision472 : ℕ := 0x4323383233324232343453333334226243334321455333233333433432532445327324233635323532434442224232743433463433222243333233233323363322333423323444333356443344433343323334464363232344323436533333433633255332235442443432224232523533443335422433334622332224445433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass472 : PLift (vtest5 989895744 256 4096 precision472 = true) := ⟨by decide +kernel⟩
private theorem block472 : Covers 989895744 991992896 :=
  covers_five 989895744 256 4096 precision472 (by decide) (by decide) pass472.down

private def precision473 : ℕ := 0x2353535423533534252252324644474733422444242422333322242353231224254342234444242232334243336262233434324533223432334354323343322246333324325423326324323433441233332645244443243253433524333335235333443424343343335245336232352424144365222334233332522533444454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass473 : PLift (vtest5 991992896 256 4096 precision473 = true) := ⟨by decide +kernel⟩
private theorem block473 : Covers 991992896 994090048 :=
  covers_five 991992896 256 4096 precision473 (by decide) (by decide) pass473.down

private def precision474 : ℕ := 0x2436333363432232342323224233543632343433332233432423334332353453334245223333322463432533322245224433365325442223323323332423233443433234443224443343335322324233335324432433223332243222224523434342333234225333334334324343333645433443722534343334233343443442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass474 : PLift (vtest5 994090048 256 4096 precision474 = true) := ⟨by decide +kernel⟩
private theorem block474 : Covers 994090048 996187200 :=
  covers_five 994090048 256 4096 precision474 (by decide) (by decide) pass474.down

private def precision475 : ℕ := 0x3234623242333334542225364432334334552434343333432334434334333534563433325233322523333332322233243342323234355333221725432543236443233332434342342332434323433233222244333224233223733533333333432424343245453433625435442436433345225344243332323442234332332423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass475 : PLift (vtest5 996187200 256 4096 precision475 = true) := ⟨by decide +kernel⟩
private theorem block475 : Covers 996187200 998284352 :=
  covers_five 996187200 256 4096 precision475 (by decide) (by decide) pass475.down

private def precision476 : ℕ := 0x42343382251353323433323422432432763433232233344323334333353634443223434332534323243243563345262326426532554333442343232444432422627433354455332343433424237333323343255343326224235224533223333363233433432343332333542352432342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass476 : PLift (vtest5 998284352 224 4096 precision476 = true) := ⟨by decide +kernel⟩
private theorem block476 : Covers 998284352 1000119360 :=
  covers_five 998284352 224 4096 precision476 (by decide) (by decide) pass476.down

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

end FiveDigits

theorem OMA.solution : OMA.R_oeis_a131617_R1.H1 := by
  intro k lo hi
  exact FiveDigits.cover40000to1000119360 k lo (by omega)
