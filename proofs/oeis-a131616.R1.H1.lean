import OMAReductions.R_oeis_a131616_R1

-- Credit: @1ptqc-KD-97bsBG-pVJG
/-! # Checking for a decimal six in powers of three

Adapted from the A131613 decimal-nine verifier for OEIS A131613.R1.H1
(https://github.com/lefttosolve2/open-math-agents/pull/142552).
This version checks for a six by requiring bits one and two and excluding bit
zero, which rules out seven. The same mask is used in the proof and in the sweep.

Each lane packs the trailing decimal digits of one power into four-bit fields.
The sweep advances even and odd exponents from separate seeds, multiplying by
nine at each step. For a digit `d` and incoming carry `c` between zero and eight,
`(15*d+c)/16` and `(9*d+c)/10` give the same quotient. Correcting the low
nibble gives the decimal remainder, and a guard nibble separates adjacent lanes.
The guard records whether at least one digit in its lane is six.
-/

namespace SixDigits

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

def hits (u x : ℕ) : ℕ := ((x>>>1) &&& (x>>>2)) &&& (u ^^^ (x &&& u))

def marks : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => 16*marks d (x/10)+(if x%10=6 then 1 else 0)

theorem hits_cons (u A b : ℕ) (hb : b<10) :
    hits (16*u+1) (16*A+b) = 16*hits u A + if b=6 then 1 else 0 := by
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
  have low : hits v x % 16 = if b=6 then 1 else 0 := by
    dsimp only [hits, v]
    rw [Nat.and_xor_distrib_left, ←Nat.and_assoc, split_and, split_and]
    change (_ ^^^ _) % 2^4 = _
    rw [Nat.xor_mod_two_pow]
    have peel (n w : ℕ) (hw : w<2) : (16*n+w)%2^4=w := by omega
    rw [peel _ _ (Nat.mod_lt _ (by decide)), peel _ _ (Nat.mod_lt _ (by decide))]
    change ((_ &&& _) % 2^1 ^^^ (_ &&& _) % 2^1) = _
    simp only [Nat.and_mod_two_pow]
    change (((x>>>1)%2 &&& (x>>>2)%2) ^^^ (((x>>>1)%2 &&& (x>>>2)%2) &&& x%2)) = _
    rw [show (x>>>1)%2=(b/2)%2 by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega,
      show (x>>>2)%2=(b/4)%2 by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega,
      show x%2=b%2 by dsimp [x]; omega]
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
    ∃ j<d, a/10^j%10=6 := by
  induction d generalizing a with
  | zero => contradiction
  | succ d ih =>
    by_cases z : a%10=6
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
    ∃ j<d, a/10^j%10=6 := by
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
    ∀ p ∈ t, ∃ j<p.1, p.2/10^j%10=6 := by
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

def vtest6 (start W T codes : ℕ) : Bool :=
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
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (9^l*p.2)/10^j%10=6 := by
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

theorem vtest6_sound (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest6 a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*(2*T)) :
    ∃ j, (3^k)/10^j%10=6 := by
  simp only [vtest6,forceN_eq,modular_spec _ _ _ _ ht,modular_spec _ _ _ _ ha,seed9_spec] at pass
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
  change 9^(r/2)*3^(a+q*(2*T)+r%2)/10^j%10=6 at dig
  rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_add,eqn] at dig
  exact ⟨j,dig⟩

private lemma nd (j : ℕ) : ∀ x : ℕ, 6 ∉ Nat.digits 10 x → x / 10 ^ j % 10 ≠ 6 := by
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
  ∀ k : ℕ, lo ≤ k → k < hi → 6 ∈ Nat.digits 10 (3^k)

theorem covers_six (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest6 a W T c=true) : Covers a (a+W*(2*T)) := by
  intro k l h
  obtain ⟨j,v⟩ := vtest6_sound a W T c ha ht pass l h
  by_contra miss
  exact nd j _ miss v

theorem covers_join {a b c : ℕ} (left : Covers a b) (right : Covers b c) : Covers a c := by
  intro k lo hi
  by_cases h : k<b
  · exact left k lo h
  · exact right k (by omega) hi

end SixDigits

namespace SixDigits

/- Each hexadecimal nibble selects 60 + 12*d decimal places for one pair of lanes.
The kernel checks the resulting precision at every exponent in the interval. -/

private def precision0 : ℕ := 0x3334232242243222233431233123323633532342443826232325333432524524362344343323333433232233333322452532333234253333432241244322331243232232332333221422423532233442322322132342333342235233323342314234351133335342222343422425443333445423323324122124323252424433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass0 : PLift (vtest6 40000 256 4096 precision0 = true) := ⟨by decide +kernel⟩
private theorem block0 : Covers 40000 2137152 :=
  covers_six 40000 256 4096 precision0 (by decide) (by decide) pass0.down

private def precision1 : ℕ := 0x3344332222523333436232231633435343253234332353433343333542623243232353413225333423332332234233232223243323232223235255332223242222326324244322362242232524334423353332252542432322224233252244253323325436624343224323422244234433323333434243432332343433242215
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass1 : PLift (vtest6 2137152 256 4096 precision1 = true) := ⟨by decide +kernel⟩
private theorem block1 : Covers 2137152 4234304 :=
  covers_six 2137152 256 4096 precision1 (by decide) (by decide) pass1.down

private def precision2 : ℕ := 0x2752327434333222423365322233533343342332232214422432424344234333343223332352432423422334355425225432432243223232532436234233223333223236233324353223233332344333432263354143442536344332332534223422343242433223344333423433334223243343234444222333122473563323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass2 : PLift (vtest6 4234304 256 4096 precision2 = true) := ⟨by decide +kernel⟩
private theorem block2 : Covers 4234304 6331456 :=
  covers_six 4234304 256 4096 precision2 (by decide) (by decide) pass2.down

private def precision3 : ℕ := 0x3325223342232332432533353432345524423233222534434553352323622323123232231344432232323232132533345354213554334332333221242333232323353233353334523543322232244332323253332122233234335443342344323353454382336242353333332233333432223433323233323523223436423433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass3 : PLift (vtest6 6331456 256 4096 precision3 = true) := ⟨by decide +kernel⟩
private theorem block3 : Covers 6331456 8428608 :=
  covers_six 6331456 256 4096 precision3 (by decide) (by decide) pass3.down

private def precision4 : ℕ := 0x2334232323432422332532233233335333322232444222434335423235532234342343323532324332322623343224323422224432333233232322333443422343325542322332223424423234332523523222332833533333522425422434544222343232333343325332322552433344243424333343342532422533322534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass4 : PLift (vtest6 8428608 256 4096 precision4 = true) := ⟨by decide +kernel⟩
private theorem block4 : Covers 8428608 10525760 :=
  covers_six 8428608 256 4096 precision4 (by decide) (by decide) pass4.down

private def precision5 : ℕ := 0x3222333334542323232423232234323242423343332364233223433323343332233333224333533333332431322223344322332332234424322321333235222313422224434342262446337543423322223433332532332252432432363443334336322663232233633333344423222324342353225333233333322322344435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass5 : PLift (vtest6 10525760 256 4096 precision5 = true) := ⟨by decide +kernel⟩
private theorem block5 : Covers 10525760 12622912 :=
  covers_six 10525760 256 4096 precision5 (by decide) (by decide) pass5.down

private def precision6 : ℕ := 0x3213437334272224333434243243233233333234222453335423322332233322433262433343222442343453223235535522224242334523224533334523323333422332425334332233253334434442273222244523254234443334232232543332323333423324232243323552242244334323633333333235334282243333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass6 : PLift (vtest6 12622912 256 4096 precision6 = true) := ⟨by decide +kernel⟩
private theorem block6 : Covers 12622912 14720064 :=
  covers_six 12622912 256 4096 precision6 (by decide) (by decide) pass6.down

private def precision7 : ℕ := 0x4336222324345352223333333155423234342424332222134353422223313223433233533334434343252433462423334531342243234534323234227452632323233362224343335332533322423236443425433234223232325343234442223252323343412233332353433524443422336222243334242433133334433324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass7 : PLift (vtest6 14720064 256 4096 precision7 = true) := ⟨by decide +kernel⟩
private theorem block7 : Covers 14720064 16817216 :=
  covers_six 14720064 256 4096 precision7 (by decide) (by decide) pass7.down

private def precision8 : ℕ := 0x2333333323363345453122444234234344342242333322542223322333454363233332323332365323422243362223332434255335233322422334232352532314532432324332244434423233453523437323322143336327322222334333353345233222323232323323313242325334424224223433122342222343343233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass8 : PLift (vtest6 16817216 256 4096 precision8 = true) := ⟨by decide +kernel⟩
private theorem block8 : Covers 16817216 18914368 :=
  covers_six 16817216 256 4096 precision8 (by decide) (by decide) pass8.down

private def precision9 : ℕ := 0x4433432243333253362432324332242423123323321534345232334422324234332423232342332233332323312342335332334422422333324345445224543324354553353653242344224331133512332434222322244244334333332132223323444552343242234223245312333343432333333432233232522223343322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass9 : PLift (vtest6 18914368 256 4096 precision9 = true) := ⟨by decide +kernel⟩
private theorem block9 : Covers 18914368 21011520 :=
  covers_six 18914368 256 4096 precision9 (by decide) (by decide) pass9.down

private def precision10 : ℕ := 0x3222264323334312222463424332222333233322534333342232332232332235343134332233232643332223343222243422233322324534324223423645242222225342333472333532332322324533343213213222463232232213232323433433332343353434334335322623223322323236335333244242353234224222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass10 : PLift (vtest6 21011520 256 4096 precision10 = true) := ⟨by decide +kernel⟩
private theorem block10 : Covers 21011520 23108672 :=
  covers_six 21011520 256 4096 precision10 (by decide) (by decide) pass10.down

private def precision11 : ℕ := 0x2441242334233223333323443224334432232324332331222434322523334334234422423333434232324241562533252323343243442326244434543333322244223345324312252324232324242322423334324323235322338233236133324535553334343432342524243142322322323335625284342363123244332232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass11 : PLift (vtest6 23108672 256 4096 precision11 = true) := ⟨by decide +kernel⟩
private theorem block11 : Covers 23108672 25205824 :=
  covers_six 23108672 256 4096 precision11 (by decide) (by decide) pass11.down

private def precision12 : ℕ := 0x3234343434222264423233232223332333322524423255323152422322532333344433342432324312522632242222276234213323323322234444232423322233332333243333232322422234342435222244223343454323323434322544343322352233254332344423335344323332333443432434243323325431324172
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass12 : PLift (vtest6 25205824 256 4096 precision12 = true) := ⟨by decide +kernel⟩
private theorem block12 : Covers 25205824 27302976 :=
  covers_six 25205824 256 4096 precision12 (by decide) (by decide) pass12.down

private def precision13 : ℕ := 0x2223333322323422324433433224333262332333333432422223232224445222232554413743222333233263333333233323254362352135433123323333224333452444322333352145252323322213333242343323322355423255323542445132254422343324442334384423224322243333424141623223333262322533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass13 : PLift (vtest6 27302976 256 4096 precision13 = true) := ⟨by decide +kernel⟩
private theorem block13 : Covers 27302976 29400128 :=
  covers_six 27302976 256 4096 precision13 (by decide) (by decide) pass13.down

private def precision14 : ℕ := 0x3343333223232533454433365343332332522334332722344523333432323342123236322433423232334224422322334333333343334334323313323235332344414432332233221324244323333353423235234233332223233423233533435134332322333543242233433242332353441233334322323223453323734634
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass14 : PLift (vtest6 29400128 256 4096 precision14 = true) := ⟨by decide +kernel⟩
private theorem block14 : Covers 29400128 31497280 :=
  covers_six 29400128 256 4096 precision14 (by decide) (by decide) pass14.down

private def precision15 : ℕ := 0x3365241245422622434334333333343443423122332422254323332242232323221243334232262333323323242331224424323322342333333422333422442524432425525242334532235233222243352432143534232432233333243242232232233245233332442335343432221224322222223424433521433232224233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass15 : PLift (vtest6 31497280 256 4096 precision15 = true) := ⟨by decide +kernel⟩
private theorem block15 : Covers 31497280 33594432 :=
  covers_six 31497280 256 4096 precision15 (by decide) (by decide) pass15.down

private def precision16 : ℕ := 0x3333233223322323624333433222233332123233433243323523254444332323132233423245343324353223132332226442533332322343343333344313333334444228243432323242324232722533232223343232213443335333353233434224244242243434333532236354313324133433234221235423322333332424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass16 : PLift (vtest6 33594432 256 4096 precision16 = true) := ⟨by decide +kernel⟩
private theorem block16 : Covers 33594432 35691584 :=
  covers_six 33594432 256 4096 precision16 (by decide) (by decide) pass16.down

private def precision17 : ℕ := 0x3323633252331522333313423332322233423232223532344424462343343214252343333323324132443324442433232323332322333444322232333532332623324223224332335324322433323332344332344234234524342225432334421244323344352422234562223233224324223222232234423352423222344234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass17 : PLift (vtest6 35691584 256 4096 precision17 = true) := ⟨by decide +kernel⟩
private theorem block17 : Covers 35691584 37788736 :=
  covers_six 35691584 256 4096 precision17 (by decide) (by decide) pass17.down

private def precision18 : ℕ := 0x4434342532533333323523223222333437132434222313324542233343132423343242233234353334523222652232644224325322242343323334331322433231324342433243324463233245434423232333323223423333322263223222335233223354533225322332233233424232133332432323473422362322443233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass18 : PLift (vtest6 37788736 256 4096 precision18 = true) := ⟨by decide +kernel⟩
private theorem block18 : Covers 37788736 39885888 :=
  covers_six 37788736 256 4096 precision18 (by decide) (by decide) pass18.down

private def precision19 : ℕ := 0x1233432322534233244422222223242223322334333323433325332335363324233324352332223333444427422264352242243433523263423323345234424424355223434132334253232243343445463233343233514344532255422254233412243343333343342334423132364242333323523442134123342233332323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass19 : PLift (vtest6 39885888 256 4096 precision19 = true) := ⟨by decide +kernel⟩
private theorem block19 : Covers 39885888 41983040 :=
  covers_six 39885888 256 4096 precision19 (by decide) (by decide) pass19.down

private def precision20 : ℕ := 0x3342242434342523173442234434343331322432223334323353422532333243333133333542343422532233332343232321235133433353242232433322433332272245532241222335245335245323334233262243422534142252431343433433342322543242353422233222432232622342424233334223231322624353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass20 : PLift (vtest6 41983040 256 4096 precision20 = true) := ⟨by decide +kernel⟩
private theorem block20 : Covers 41983040 44080192 :=
  covers_six 41983040 256 4096 precision20 (by decide) (by decide) pass20.down

private def precision21 : ℕ := 0x3633233437321325333232221532333423243443323342343634324362242222243243435322252233333372333455233232233234422642423642444433244334222313242333244335333233232232352124343326263223232355223244322234252232225342233224333164334333434333243233343434342622343342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass21 : PLift (vtest6 44080192 256 4096 precision21 = true) := ⟨by decide +kernel⟩
private theorem block21 : Covers 44080192 46177344 :=
  covers_six 44080192 256 4096 precision21 (by decide) (by decide) pass21.down

private def precision22 : ℕ := 0x3333433343322314436424523463241445133234323332222343242253124533332232237322232323342222132133422233222522532244322324342314222233441453233134335242422332333324332243443424534332324454334223444322514233243329433333222332443253333254424324332434162332334223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass22 : PLift (vtest6 46177344 256 4096 precision22 = true) := ⟨by decide +kernel⟩
private theorem block22 : Covers 46177344 48274496 :=
  covers_six 46177344 256 4096 precision22 (by decide) (by decide) pass22.down

private def precision23 : ℕ := 0x4222333333344433332423432343444223262233333643234432323323231332233332332343312224242153322333333323335254332235232234343263332323232232533344332247222324325322432232344624234333322452432543232332242323341223632334223333253235333433422323434333232433323644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass23 : PLift (vtest6 48274496 256 4096 precision23 = true) := ⟨by decide +kernel⟩
private theorem block23 : Covers 48274496 50371648 :=
  covers_six 48274496 256 4096 precision23 (by decide) (by decide) pass23.down

private def precision24 : ℕ := 0x2345442334324326344344234422433222443343232433333343543223432355332343433224342332244442642332333332242224222423213533224234323332524223342444222334421433343333332233332322354324242233423222214434243453252233222533432233332232222243332222223443363333343232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass24 : PLift (vtest6 50371648 256 4096 precision24 = true) := ⟨by decide +kernel⟩
private theorem block24 : Covers 50371648 52468800 :=
  covers_six 50371648 256 4096 precision24 (by decide) (by decide) pass24.down

private def precision25 : ℕ := 0x3323242223533542433224522435322223634333432325342333224343322345323432234283123232342242234434222223274222464336533245333253424233233442324333543452423435343424322433323234232233233438224334423322223313324425313222323423354523241423234433334622333432442224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass25 : PLift (vtest6 52468800 256 4096 precision25 = true) := ⟨by decide +kernel⟩
private theorem block25 : Covers 52468800 54565952 :=
  covers_six 52468800 256 4096 precision25 (by decide) (by decide) pass25.down

private def precision26 : ℕ := 0x2422522343434432322422342223343233435432333323333332524141233534333322424345333333344214232623534323332222333343324322344222443222332532244233235432434252222433322223333124233223421227233443524362213323337234242323353632226332342332213344332223422323333212
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass26 : PLift (vtest6 54565952 256 4096 precision26 = true) := ⟨by decide +kernel⟩
private theorem block26 : Covers 54565952 56663104 :=
  covers_six 54565952 256 4096 precision26 (by decide) (by decide) pass26.down

private def precision27 : ℕ := 0x2343343323333352342373422422542332362345333272234334434414243223343424232624424342253434324342242324343265521533315623344324432423342733243333222332323324324343323243263352322544543353426332426234324343534326222216534343323424443422433244356454333232343242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass27 : PLift (vtest6 56663104 256 4096 precision27 = true) := ⟨by decide +kernel⟩
private theorem block27 : Covers 56663104 58760256 :=
  covers_six 56663104 256 4096 precision27 (by decide) (by decide) pass27.down

private def precision28 : ℕ := 0x4255322532324222425434232523343354333223352432254232445223433333432322242332442623334322224333322432233343234332323233732343344224323333332332323243314233232258523423333542454333233343223344252434343322353422322432223432323222232332423322433314243423353333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass28 : PLift (vtest6 58760256 256 4096 precision28 = true) := ⟨by decide +kernel⟩
private theorem block28 : Covers 58760256 60857408 :=
  covers_six 58760256 256 4096 precision28 (by decide) (by decide) pass28.down

private def precision29 : ℕ := 0x2323242822143343422232246433223323344335342424443333435442544333243323435222423233454233264252533312241262322443333333444423323245343533326343446332433443342222332433342333343124252344444443234433223322223223533232344232333434324332522234534342443344323123
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass29 : PLift (vtest6 60857408 256 4096 precision29 = true) := ⟨by decide +kernel⟩
private theorem block29 : Covers 60857408 62954560 :=
  covers_six 60857408 256 4096 precision29 (by decide) (by decide) pass29.down

private def precision30 : ℕ := 0x342333323233322222324352322b422252535622332332233432233242223242224333433255333335332242823233333335462336123434333433244335473324331343321324324422231333334434442233133422243244342432425223322322224433633322315222433325432324333332633232252323332342533234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass30 : PLift (vtest6 62954560 256 4096 precision30 = true) := ⟨by decide +kernel⟩
private theorem block30 : Covers 62954560 65051712 :=
  covers_six 62954560 256 4096 precision30 (by decide) (by decide) pass30.down

private def precision31 : ℕ := 0x2323232233232743443323345326223324332333334231332223323333323332432424222323252223232233322444622242122222223322332433235322325233223243322523355354233333532323245332142356333323222533533453622334253122324422253245453526332523343244223434444234323312233245
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass31 : PLift (vtest6 65051712 256 4096 precision31 = true) := ⟨by decide +kernel⟩
private theorem block31 : Covers 65051712 67148864 :=
  covers_six 65051712 256 4096 precision31 (by decide) (by decide) pass31.down

private def precision32 : ℕ := 0x3436332364343347322244232352232343333233122133432242333433342225344413355452233324423244544234233242346322226442242453324362433422321135243223423224133234422222233434332343442242333353223325244332732323242234335242434326331343332222354483223323322223225443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass32 : PLift (vtest6 67148864 256 4096 precision32 = true) := ⟨by decide +kernel⟩
private theorem block32 : Covers 67148864 69246016 :=
  covers_six 67148864 256 4096 precision32 (by decide) (by decide) pass32.down

private def precision33 : ℕ := 0x2522325433235352733434343432332434335422224253433224342123434222232443333354234553334333523333443236326323422334433373274424341423434225432643233543533244231343233434226235343455233235323233233423334332324533358222432453234322532333332422332245325224333442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass33 : PLift (vtest6 69246016 256 4096 precision33 = true) := ⟨by decide +kernel⟩
private theorem block33 : Covers 69246016 71343168 :=
  covers_six 69246016 256 4096 precision33 (by decide) (by decide) pass33.down

private def precision34 : ℕ := 0x3324434332443343432342344236223222332232333463322332353323424212432323423327223454334322343743225243234235232343533423233422433423533243522332372324364343224333322243233234444235353542354243342333224253422333221333353332322637333344322233343522222233223334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass34 : PLift (vtest6 71343168 256 4096 precision34 = true) := ⟨by decide +kernel⟩
private theorem block34 : Covers 71343168 73440320 :=
  covers_six 71343168 256 4096 precision34 (by decide) (by decide) pass34.down

private def precision35 : ℕ := 0x3342244333332242232433434533452522342332433353332473454223243332433333534363143232252522333435634333252233323553434223355332223232243233232242325333343222333423113332523262234634312931323222334333422524433223332323324272223232644425532322362223335334434225
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass35 : PLift (vtest6 73440320 256 4096 precision35 = true) := ⟨by decide +kernel⟩
private theorem block35 : Covers 73440320 75537472 :=
  covers_six 73440320 256 4096 precision35 (by decide) (by decide) pass35.down

private def precision36 : ℕ := 0x3224333232434233254333532273233354435222243233223544534533323453322242433343334523222523274432222332334433322224124232233226333435432334264225123332233634233131433532432333232551423242334232343362332433333322215253222443332323443322534243535334423424323333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass36 : PLift (vtest6 75537472 256 4096 precision36 = true) := ⟨by decide +kernel⟩
private theorem block36 : Covers 75537472 77634624 :=
  covers_six 75537472 256 4096 precision36 (by decide) (by decide) pass36.down

private def precision37 : ℕ := 0x2233324223233423232235454323533322333133233233233132434333433253333323333433333544433853333322333333335323633233322322432543342423234352322323335232433332235336233432223432323332232552344432233233352322432432225323224345522233425234344244223432224323242654
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass37 : PLift (vtest6 77634624 256 4096 precision37 = true) := ⟨by decide +kernel⟩
private theorem block37 : Covers 77634624 79731776 :=
  covers_six 77634624 256 4096 precision37 (by decide) (by decide) pass37.down

private def precision38 : ℕ := 0x3234423223333334533363324233433322373344222234423233323332332324224232434323332331233123334443422223223223333234232242313433234242423333333235444233333232442224342345233344243331324223252144322322535333326224343534343223243385233533333533313333322243322323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass38 : PLift (vtest6 79731776 256 4096 precision38 = true) := ⟨by decide +kernel⟩
private theorem block38 : Covers 79731776 81828928 :=
  covers_six 79731776 256 4096 precision38 (by decide) (by decide) pass38.down

private def precision39 : ℕ := 0x2523243622442233234423242342523343223333232223223334222223432322331353222532422323543333234352456342224244224332233223543342253332425222334613523322223222443332446342213225422422244271423552123443423442433443253325324234323335132232333132224333423322522234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass39 : PLift (vtest6 81828928 256 4096 precision39 = true) := ⟨by decide +kernel⟩
private theorem block39 : Covers 81828928 83926080 :=
  covers_six 81828928 256 4096 precision39 (by decide) (by decide) pass39.down

private def precision40 : ℕ := 0x3325322232325233335242424334274444433342244222364342432632232323323532246433322324223423342433223423142243544333323237332332333333233233234322342332143343333233333252333442323345422422332243434343423333122222572333235253453443342222243233244442431242222334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass40 : PLift (vtest6 83926080 256 4096 precision40 = true) := ⟨by decide +kernel⟩
private theorem block40 : Covers 83926080 86023232 :=
  covers_six 83926080 256 4096 precision40 (by decide) (by decide) pass40.down

private def precision41 : ℕ := 0x3322234222525232332244243323433324263332335533344233353342332343442346432424412433434233323333324224333223423332123331323324243343322542333232423542323234223224253434232434242322624433343332524443442242453424313222325342342363421544153322522243342322334424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass41 : PLift (vtest6 86023232 256 4096 precision41 = true) := ⟨by decide +kernel⟩
private theorem block41 : Covers 86023232 88120384 :=
  covers_six 86023232 256 4096 precision41 (by decide) (by decide) pass41.down

private def precision42 : ℕ := 0x2233232322324334332333323255434235344323423625343435343332333322345223223324433422244432333264242222232223532222322322225332235343631433232133224253431344342332133335224324344422335232325346332233443222332343232423222322223282353315333343443324533454224222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass42 : PLift (vtest6 88120384 256 4096 precision42 = true) := ⟨by decide +kernel⟩
private theorem block42 : Covers 88120384 90217536 :=
  covers_six 88120384 256 4096 precision42 (by decide) (by decide) pass42.down

private def precision43 : ℕ := 0x3222233234453334345224734432223233242332333323233234342432323333342332534232413222623363431344234323223322424332233233323333423233254332523232132332732324335232233332345123222333422433233223212342254222333122624223244334263333144232624432523334333432443222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass43 : PLift (vtest6 90217536 256 4096 precision43 = true) := ⟨by decide +kernel⟩
private theorem block43 : Covers 90217536 92314688 :=
  covers_six 90217536 256 4096 precision43 (by decide) (by decide) pass43.down

private def precision44 : ℕ := 0x4424334426223223323432433434444332212332332323331223432632234423253233232432344753324232343221224233332234432232231354223333332432422431326322623433332422231342245343343324123153322334353242322344333223223534623322322232422554232324322332232442433422443234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass44 : PLift (vtest6 92314688 256 4096 precision44 = true) := ⟨by decide +kernel⟩
private theorem block44 : Covers 92314688 94411840 :=
  covers_six 92314688 256 4096 precision44 (by decide) (by decide) pass44.down

private def precision45 : ℕ := 0x2224233222233322542435442233523343235233342434222422433324352233332235234232442433322334424423346333332835632333422122324531333423933343243334332333525343322537332123334255224234233353522443231323343342423424235323322532242333262333251634232336345344239623
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass45 : PLift (vtest6 94411840 256 4096 precision45 = true) := ⟨by decide +kernel⟩
private theorem block45 : Covers 94411840 96508992 :=
  covers_six 94411840 256 4096 precision45 (by decide) (by decide) pass45.down

private def precision46 : ℕ := 0x3334243314362254423322633323263316444233342542444423212322443154252333253224344432433344322431224542433434321263444333223444334223433223334422334243332334333235328232323353233332335362322332812432232423323333244233424235433436332244323233423532233223232242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass46 : PLift (vtest6 96508992 256 4096 precision46 = true) := ⟨by decide +kernel⟩
private theorem block46 : Covers 96508992 98606144 :=
  covers_six 96508992 256 4096 precision46 (by decide) (by decide) pass46.down

private def precision47 : ℕ := 0x3224322823334324233353422333244233233342234343333455223333434334233332533533422323423524425433333322353423344232352533236322535344428421333324222234342253453334443223233343234244323353333233324325332324232331449333233435325434343223333324422233122433442323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass47 : PLift (vtest6 98606144 256 4096 precision47 = true) := ⟨by decide +kernel⟩
private theorem block47 : Covers 98606144 100703296 :=
  covers_six 98606144 256 4096 precision47 (by decide) (by decide) pass47.down

private def precision48 : ℕ := 0x3324333222233334334633352322333223322242232323425433323233233332222342225321422233444333233233333323324457332342343334453434222436223934334232323542423422221342334244324323221323424535313354342232243232232233334324434334323434364423323362432443423324433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass48 : PLift (vtest6 100703296 256 4096 precision48 = true) := ⟨by decide +kernel⟩
private theorem block48 : Covers 100703296 102800448 :=
  covers_six 100703296 256 4096 precision48 (by decide) (by decide) pass48.down

private def precision49 : ℕ := 0x5723433244332332223343414253223234222424322243332344452432322334221375322243432234233323233433322245432422333336352133224442214346333324334143344253543246233533424333445323353543335332434233424221335353223232422233323343122634322223334443244522433332333644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass49 : PLift (vtest6 102800448 256 4096 precision49 = true) := ⟨by decide +kernel⟩
private theorem block49 : Covers 102800448 104897600 :=
  covers_six 102800448 256 4096 precision49 (by decide) (by decide) pass49.down

private def precision50 : ℕ := 0x2434344232334333131623443333223333232243443223222343332444443341443333312433323445254423333623423453233234523342443343423332534223234334225222333224332373444343343243233322533425423333322122223343232233212333432424563242325333222424344342233422143422242436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass50 : PLift (vtest6 104897600 256 4096 precision50 = true) := ⟨by decide +kernel⟩
private theorem block50 : Covers 104897600 106994752 :=
  covers_six 104897600 256 4096 precision50 (by decide) (by decide) pass50.down

private def precision51 : ℕ := 0x3134333432553235325244223232322523222425434335245335342233233332424332333332233224322323522442245333322223333332364322322322634432333344422332424332334252333642233333323326422233342332353253422422432242334343453324343332523432223332433323334333343523233322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass51 : PLift (vtest6 106994752 256 4096 precision51 = true) := ⟨by decide +kernel⟩
private theorem block51 : Covers 106994752 109091904 :=
  covers_six 106994752 256 4096 precision51 (by decide) (by decide) pass51.down

private def precision52 : ℕ := 0x4322434333421333342333322312445342232434342334324543332443333352434542325435333423433443332243233233344353322422235333323343344423322343224434333433333333346232432444332224444253331424223334332222422443334235423363333233342233435333432333322263243323234232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass52 : PLift (vtest6 109091904 256 4096 precision52 = true) := ⟨by decide +kernel⟩
private theorem block52 : Covers 109091904 111189056 :=
  covers_six 109091904 256 4096 precision52 (by decide) (by decide) pass52.down

private def precision53 : ℕ := 0x4234433344343223523353542423333332423233323254253283322222245362233323224442398342243354322245323352333495332334424462331433323335323343132353335234239333322323332232332322322334433413324332342322632225232344324132353332343332446425442323323534321334333224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass53 : PLift (vtest6 111189056 256 4096 precision53 = true) := ⟨by decide +kernel⟩
private theorem block53 : Covers 111189056 113286208 :=
  covers_six 111189056 256 4096 precision53 (by decide) (by decide) pass53.down

private def precision54 : ℕ := 0x3422233423323343434333333224143333643233244323532333236253232543333133343232353423333332333123523542523333333235333344323234432323334333335323433323313242544452234234343242332232413322332235332343432332322432232342353344254383532453342322432453244243353333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass54 : PLift (vtest6 113286208 256 4096 precision54 = true) := ⟨by decide +kernel⟩
private theorem block54 : Covers 113286208 115383360 :=
  covers_six 113286208 256 4096 precision54 (by decide) (by decide) pass54.down

private def precision55 : ℕ := 0x4933334442332145523437233234363338233244352322362432632244353434343323233324233745154324254325323235332334323333322344223435636245342334253332344433234323344353324332342232313243343432123233223216435343243223445435533333334442223154433443612222315664342236
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass55 : PLift (vtest6 115383360 256 4096 precision55 = true) := ⟨by decide +kernel⟩
private theorem block55 : Covers 115383360 117480512 :=
  covers_six 115383360 256 4096 precision55 (by decide) (by decide) pass55.down

private def precision56 : ℕ := 0x2342424234243241433342334225232342333234324533423223262544233432332232532222442354642223222333753233344464533325232325622235634246333324223234422243623333225332363433442223222223432347332223143433342244443433233442424323253552232722371242434333453332134332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass56 : PLift (vtest6 117480512 256 4096 precision56 = true) := ⟨by decide +kernel⟩
private theorem block56 : Covers 117480512 119577664 :=
  covers_six 117480512 256 4096 precision56 (by decide) (by decide) pass56.down

private def precision57 : ℕ := 0x4334233243243326223334233232423223343334223334353352226432532332534342323335443332312324322323352333342333533433222423354232313533223323233324352122322344423315433352322322322222327434233333333662433312445342333335354442233223333224314333233324324433223232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass57 : PLift (vtest6 119577664 256 4096 precision57 = true) := ⟨by decide +kernel⟩
private theorem block57 : Covers 119577664 121674816 :=
  covers_six 119577664 256 4096 precision57 (by decide) (by decide) pass57.down

private def precision58 : ℕ := 0x3442333237434432342323324432422332234425323244332334323222233343143443332233432223344433232343333232433423337322432242352323222154324246412325233343244234433243343333455224223442223542323433234322623423332224224224355412433244335242326344332233634553334243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass58 : PLift (vtest6 121674816 256 4096 precision58 = true) := ⟨by decide +kernel⟩
private theorem block58 : Covers 121674816 123771968 :=
  covers_six 121674816 256 4096 precision58 (by decide) (by decide) pass58.down

private def precision59 : ℕ := 0x4652452233423345223334223232334332222425232333334345533253433342245524336343235452424333325232323362333344333323643352532445235321233223346423432322324423233222243533323322434234333443322232233333315333133225353434453333432343233225344233443344432245251233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass59 : PLift (vtest6 123771968 256 4096 precision59 = true) := ⟨by decide +kernel⟩
private theorem block59 : Covers 123771968 125869120 :=
  covers_six 123771968 256 4096 precision59 (by decide) (by decide) pass59.down

private def precision60 : ℕ := 0x3234733634322533525433335353232343352244334225233324424454224233353623122333324623422233323431533263223422332222322324432247322332322344222232323634352322332424341433333333222182344422442233533233222232423252423233453234334243223444424334325535224324233245
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass60 : PLift (vtest6 125869120 256 4096 precision60 = true) := ⟨by decide +kernel⟩
private theorem block60 : Covers 125869120 127966272 :=
  covers_six 125869120 256 4096 precision60 (by decide) (by decide) pass60.down

private def precision61 : ℕ := 0x32242345333632333333333222443445354323224323323423422323443243233232332244222353243343322336243323435363444233442333233322333522413537234232224333423332533233324535334345233322523123242233436225333345326322422332121b2322224223332432232235332425454432223234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass61 : PLift (vtest6 127966272 256 4096 precision61 = true) := ⟨by decide +kernel⟩
private theorem block61 : Covers 127966272 130063424 :=
  covers_six 127966272 256 4096 precision61 (by decide) (by decide) pass61.down

private def precision62 : ℕ := 0x2443243323433332234332333422435434325332322232433334224443332232525344322724333234452634332343345234335255423244222353234355333334434422322333522223344433254444232332432423424223342254343552452322252432326343432532244243334333423343332432562323223422234234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass62 : PLift (vtest6 130063424 256 4096 precision62 = true) := ⟨by decide +kernel⟩
private theorem block62 : Covers 130063424 132160576 :=
  covers_six 130063424 256 4096 precision62 (by decide) (by decide) pass62.down

private def precision63 : ℕ := 0x3232223242325323342323533423343233342434322222334331243534242323333323233443315734132332232326224533234222724333334332333332243333333322333233622363331334434323233323432232333343243222224426333432222343322332423322423333244232425364222253245443534242122235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass63 : PLift (vtest6 132160576 256 4096 precision63 = true) := ⟨by decide +kernel⟩
private theorem block63 : Covers 132160576 134257728 :=
  covers_six 132160576 256 4096 precision63 (by decide) (by decide) pass63.down

private def precision64 : ℕ := 0x3222133423231363322262553333334423233323264543332322333383343223232222332222523334843332423522342223323442225433333333333347324423235524323323344453324234444334224333223466323434233344332245433134323334422232234223324234941322344232215522523253433224235333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass64 : PLift (vtest6 134257728 256 4096 precision64 = true) := ⟨by decide +kernel⟩
private theorem block64 : Covers 134257728 136354880 :=
  covers_six 134257728 256 4096 precision64 (by decide) (by decide) pass64.down

private def precision65 : ℕ := 0x4213432513433223332323426632224334333433323333232252442322532344333425433533324523222353242623332423243332434542222232322223243225522234242243422423234434333335324433233634323323533322222434433345224632342342244343322333253533224223232233533242432322323353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass65 : PLift (vtest6 136354880 256 4096 precision65 = true) := ⟨by decide +kernel⟩
private theorem block65 : Covers 136354880 138452032 :=
  covers_six 136354880 256 4096 precision65 (by decide) (by decide) pass65.down

private def precision66 : ℕ := 0x435222264123b362433523433233331222163322323323373222424233423334332333442254342325452233644432323334423332413332322224253232233333243222434331332243524153334432433323222332233332333343522354222333343523363533342252343252364343325234323545323433442332284225
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass66 : PLift (vtest6 138452032 256 4096 precision66 = true) := ⟨by decide +kernel⟩
private theorem block66 : Covers 138452032 140549184 :=
  covers_six 138452032 256 4096 precision66 (by decide) (by decide) pass66.down

private def precision67 : ℕ := 0x4224254333342231222454735321223243332222522332332322323333332337325432344243343233333244233452232333322332354233233332224312223352342313224323344355334132333353233334233325343322223324334334323324243343222423463226232322222322441144232324332322342332331323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass67 : PLift (vtest6 140549184 256 4096 precision67 = true) := ⟨by decide +kernel⟩
private theorem block67 : Covers 140549184 142646336 :=
  covers_six 140549184 256 4096 precision67 (by decide) (by decide) pass67.down

private def precision68 : ℕ := 0x3174556333332443613335323314553223324322332233424422244334342232223333653333332332233253434233224332436235353322214323423232393333322433334242233332452233223314444533224334232333333445441223323233234432321324344222226322322333322422232334223332522432534234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass68 : PLift (vtest6 142646336 256 4096 precision68 = true) := ⟨by decide +kernel⟩
private theorem block68 : Covers 142646336 144743488 :=
  covers_six 142646336 256 4096 precision68 (by decide) (by decide) pass68.down

private def precision69 : ℕ := 0x2536324332353332332343433232442323442342325324533243234323233342323422362435445364325253323463234433223755222434343233323233563334532443432353333332252334343272343534332425132326243222322233344223343423231344332333234452342323334333434213222344322235244334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass69 : PLift (vtest6 144743488 256 4096 precision69 = true) := ⟨by decide +kernel⟩
private theorem block69 : Covers 144743488 146840640 :=
  covers_six 144743488 256 4096 precision69 (by decide) (by decide) pass69.down

private def precision70 : ℕ := 0x2232233333534332443324543224433823232222613332422242342323333236422233232234252243331223322322323456323332342222442342422214334453342335333144254332323222214432242434324523432234323422132434344422243423223435342233243234344242422226323354225246522323322332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass70 : PLift (vtest6 146840640 256 4096 precision70 = true) := ⟨by decide +kernel⟩
private theorem block70 : Covers 146840640 148937792 :=
  covers_six 146840640 256 4096 precision70 (by decide) (by decide) pass70.down

private def precision71 : ℕ := 0x2232123353523225423223223443333234343242336532432124433555443342252534222242332322322343522323333433232324233332323234325222432432544324233232343355464333422323223533242423223331334622523224254322222343335214332551333323323413225243465232344233323325234234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass71 : PLift (vtest6 148937792 256 4096 precision71 = true) := ⟨by decide +kernel⟩
private theorem block71 : Covers 148937792 151034944 :=
  covers_six 148937792 256 4096 precision71 (by decide) (by decide) pass71.down

private def precision72 : ℕ := 0x4222432433733333325334262323123433322333334343454223423434424342333343445427331523432233352423433242222525423232242244323324243215322342253342333323224233254557236246341343553422245321441222432522323423433224443323324144342333323533243223423234322232342333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass72 : PLift (vtest6 151034944 256 4096 precision72 = true) := ⟨by decide +kernel⟩
private theorem block72 : Covers 151034944 153132096 :=
  covers_six 151034944 256 4096 precision72 (by decide) (by decide) pass72.down

private def precision73 : ℕ := 0x5424223334335423623332332323224332343223334242523354625322323332433233343323323423233333323442322454342527526323332523332342423232223328233364344321433442222344443343332423234332222232333322214233333444143234233333243334231362242322233145333334223222224235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass73 : PLift (vtest6 153132096 256 4096 precision73 = true) := ⟨by decide +kernel⟩
private theorem block73 : Covers 153132096 155229248 :=
  covers_six 153132096 256 4096 precision73 (by decide) (by decide) pass73.down

private def precision74 : ℕ := 0x4333533324332244522233383233324232323442234233532433522243433232421222332523332244333333354232323433472446334222425333423532232422334133212225733223322332434424523223323342321323464432334243343332442433533324225343143222432243232333624434223344323234223244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass74 : PLift (vtest6 155229248 256 4096 precision74 = true) := ⟨by decide +kernel⟩
private theorem block74 : Covers 155229248 157326400 :=
  covers_six 155229248 256 4096 precision74 (by decide) (by decide) pass74.down

private def precision75 : ℕ := 0x234442342436533342224443222323222223523332223233422223b522332332232422334332342224234213323445552642224233444222436324232543324433443233533623333232343423332332332233224222341542434342252423322332333323433453453424346233212422423224232343343222333522323333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass75 : PLift (vtest6 157326400 256 4096 precision75 = true) := ⟨by decide +kernel⟩
private theorem block75 : Covers 157326400 159423552 :=
  covers_six 157326400 256 4096 precision75 (by decide) (by decide) pass75.down

private def precision76 : ℕ := 0x4422234453233223223433353113433225443533334522337342322322332322224225433325334342262433334223234233242334322323143332423433222422423283435345323333542424334474235523334342534254344442243432332234421344452323234124433234323422224333422332233224333323243422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass76 : PLift (vtest6 159423552 256 4096 precision76 = true) := ⟨by decide +kernel⟩
private theorem block76 : Covers 159423552 161520704 :=
  covers_six 159423552 256 4096 precision76 (by decide) (by decide) pass76.down

private def precision77 : ℕ := 0x4633534624243441332243232444233523433334433342423333333333223323522242223633325337345234421523323423243124233322243423332442233323323422244321323426333224243533543533431432322433233334454322345232212433222253252313473245352334254244232232232232331233233222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass77 : PLift (vtest6 161520704 256 4096 precision77 = true) := ⟨by decide +kernel⟩
private theorem block77 : Covers 161520704 163617856 :=
  covers_six 161520704 256 4096 precision77 (by decide) (by decide) pass77.down

private def precision78 : ℕ := 0x3424433423333322357243262234334324522323233323434224223445323533322533313324433333424323332423425315342223421333524323326235232133642432352244323134243432442433332236542433523354333435223223442422323234333335345423334345333233332322332324332242323431232433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass78 : PLift (vtest6 163617856 256 4096 precision78 = true) := ⟨by decide +kernel⟩
private theorem block78 : Covers 163617856 165715008 :=
  covers_six 163617856 256 4096 precision78 (by decide) (by decide) pass78.down

private def precision79 : ℕ := 0x4212223335323333433342352443262322444432532334232233225432343334224524227342444222332443243252335233233332212437412523334223332324332342422333512b42222423238423332324243326338224233264333423333424322243344543342234423325433244325323244242434432323243532422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass79 : PLift (vtest6 165715008 256 4096 precision79 = true) := ⟨by decide +kernel⟩
private theorem block79 : Covers 165715008 167812160 :=
  covers_six 165715008 256 4096 precision79 (by decide) (by decide) pass79.down

private def precision80 : ℕ := 0x4434235133522332433232323243442123213253744432353333234422624233224333455353223332245653433432323262332812423232354442333324134554321334325243333333233323243342433532223234627232242444332446225342244444244324233335335152322233322324333232323332313232352433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass80 : PLift (vtest6 167812160 256 4096 precision80 = true) := ⟨by decide +kernel⟩
private theorem block80 : Covers 167812160 169909312 :=
  covers_six 167812160 256 4096 precision80 (by decide) (by decide) pass80.down

private def precision81 : ℕ := 0x3334323232222244343442433336334331333323432343313353334332253136542342432332223344232273323333322322324364314435432444323432522222333341384143433342362334344342242523213325322232334533223323243245242322422423323434234424323222233442324322334225422233533342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass81 : PLift (vtest6 169909312 256 4096 precision81 = true) := ⟨by decide +kernel⟩
private theorem block81 : Covers 169909312 172006464 :=
  covers_six 169909312 256 4096 precision81 (by decide) (by decide) pass81.down

private def precision82 : ℕ := 0x2332243222353322323434335322122256353413323222223327442342233342534234342423323234343323454345233546323243442224423232243435222523523234232233232332262223333322633334324322422323443233335345342253332342435324334222325353333232233233124644324433322333322626
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass82 : PLift (vtest6 172006464 256 4096 precision82 = true) := ⟨by decide +kernel⟩
private theorem block82 : Covers 172006464 174103616 :=
  covers_six 172006464 256 4096 precision82 (by decide) (by decide) pass82.down

private def precision83 : ℕ := 0x4533423322522223535335244234262322433223433332432334333327438334333432252332232383555422343233322443332321423433342333432222233532333324352332322332332353333432425333334444232332454211434222334436323443221332263234324223323332333224233525322452843232224324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass83 : PLift (vtest6 174103616 256 4096 precision83 = true) := ⟨by decide +kernel⟩
private theorem block83 : Covers 174103616 176200768 :=
  covers_six 174103616 256 4096 precision83 (by decide) (by decide) pass83.down

private def precision84 : ℕ := 0x2453243324242352344233233422323333352332231222423233333233335425633433334323331334232433365233432234333433622322422233422333233233244322333223232335322433345323433542465824423532323212233326222343163433243233353122134432235423544336223333232444333333354343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass84 : PLift (vtest6 176200768 256 4096 precision84 = true) := ⟨by decide +kernel⟩
private theorem block84 : Covers 176200768 178297920 :=
  covers_six 176200768 256 4096 precision84 (by decide) (by decide) pass84.down

private def precision85 : ℕ := 0x2322432223233235433232244324342363434332432423433333424532343333244442225224223342333342123242344443321423233224436833224332422322233243323342333242434243232235452723433323343432253231253232424242334342332332322432322442243342427332343343433533332333333543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass85 : PLift (vtest6 178297920 256 4096 precision85 = true) := ⟨by decide +kernel⟩
private theorem block85 : Covers 178297920 180395072 :=
  covers_six 178297920 256 4096 precision85 (by decide) (by decide) pass85.down

private def precision86 : ℕ := 0x2334252252423223332342342232332223444254333333221333423225223323233413333333532333123322432536133433433222423263222523322532243342222522324233242722233224332334332232722433424342424252133366424323534432222323342333364423355332334323532342334353434244213333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass86 : PLift (vtest6 180395072 256 4096 precision86 = true) := ⟨by decide +kernel⟩
private theorem block86 : Covers 180395072 182492224 :=
  covers_six 180395072 256 4096 precision86 (by decide) (by decide) pass86.down

private def precision87 : ℕ := 0x4423332323232423322434232332331123353223332233544322333343233323322333232334433354332233435222342324224223322222323234234336333224441433343233223523426322432325452333322233633322424223333352343332332233423332333533234223223433234423322345334443222432423344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass87 : PLift (vtest6 182492224 256 4096 precision87 = true) := ⟨by decide +kernel⟩
private theorem block87 : Covers 182492224 184589376 :=
  covers_six 182492224 256 4096 precision87 (by decide) (by decide) pass87.down

private def precision88 : ℕ := 0x3233446642223344423543223434433334333442223322122432323246335343422243242242343224353326243322443323242333434234233233352343223314435332234232235342362433252133323232544344332423322222333233322222462332222333343444232413323553624232233232335253343442223344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass88 : PLift (vtest6 184589376 256 4096 precision88 = true) := ⟨by decide +kernel⟩
private theorem block88 : Covers 184589376 186686528 :=
  covers_six 184589376 256 4096 precision88 (by decide) (by decide) pass88.down

private def precision89 : ℕ := 0x3623226333326242432233233333323343333232343422633344524441522333423422333333553341222233232322235333234243532333522322432454221334323332223253733343263334232234333323522224322433533223342432233232373233254223323232236441433333224222213422164221425324323322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass89 : PLift (vtest6 186686528 256 4096 precision89 = true) := ⟨by decide +kernel⟩
private theorem block89 : Covers 186686528 188783680 :=
  covers_six 186686528 256 4096 precision89 (by decide) (by decide) pass89.down

private def precision90 : ℕ := 0x4232334243542333225432334423222432432222334233213433422344423552433264524322335243233322222552432232323334232232234323323344434334332323225422232333322423232332423424343154263223353222433322232434432632354423522633531323243332452422342335225222322314333242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass90 : PLift (vtest6 188783680 256 4096 precision90 = true) := ⟨by decide +kernel⟩
private theorem block90 : Covers 188783680 190880832 :=
  covers_six 188783680 256 4096 precision90 (by decide) (by decide) pass90.down

private def precision91 : ℕ := 0x2422223225522324333345322332252243422323334244331332243422323325322324233423352325222443425333232641223223445224333335623223422432423444571432254634433224242435345323325234333541234342223344332352333432434373362232252342435422423222352423322232135324412524
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass91 : PLift (vtest6 190880832 256 4096 precision91 = true) := ⟨by decide +kernel⟩
private theorem block91 : Covers 190880832 192977984 :=
  covers_six 190880832 256 4096 precision91 (by decide) (by decide) pass91.down

private def precision92 : ℕ := 0x2222225323323333322233342242243444343365232223232252244441322333122324433254225342234332322222473223333323234542342234352233434443323243344354224236332233324232436532334432243344324333443224313621233333333322442624212323324442544332433443351323232332423222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass92 : PLift (vtest6 192977984 256 4096 precision92 = true) := ⟨by decide +kernel⟩
private theorem block92 : Covers 192977984 195075136 :=
  covers_six 192977984 256 4096 precision92 (by decide) (by decide) pass92.down

private def precision93 : ℕ := 0x2233323363232425324324424235342332233233352323332226432424443124433342344372333423223445334323243334323535333323422223733324443333343224334332223342334434332342253242422223234224323435224233544623423232434232244223132224337243222543363343343334322624242223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass93 : PLift (vtest6 195075136 256 4096 precision93 = true) := ⟨by decide +kernel⟩
private theorem block93 : Covers 195075136 197172288 :=
  covers_six 195075136 256 4096 precision93 (by decide) (by decide) pass93.down

private def precision94 : ℕ := 0x3733233222523333333243232423514323643345323222123323224433422424253313223343334323541333323423333232223232324423431323433334323333334333344232322334444243453224222422344274233333332534323333232342243442332532543252473222352344343432333332344222242242222333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass94 : PLift (vtest6 197172288 256 4096 precision94 = true) := ⟨by decide +kernel⟩
private theorem block94 : Covers 197172288 199269440 :=
  covers_six 197172288 256 4096 precision94 (by decide) (by decide) pass94.down

private def precision95 : ℕ := 0x2533212434233232323113124333234424343373423334433326322223522133235332346452334344534222335323343342534422223383332321223353422325313332332233334443454253363343422464354422422332336234243322333344422333342362233622236323224322422232232442242233232485424342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass95 : PLift (vtest6 199269440 256 4096 precision95 = true) := ⟨by decide +kernel⟩
private theorem block95 : Covers 199269440 201366592 :=
  covers_six 199269440 256 4096 precision95 (by decide) (by decide) pass95.down

private def precision96 : ℕ := 0x3513443224423124232234333333433325382332223322333343142242452333333333334632332124245333342353343633512333323432222232433554343242423343543233234352323333323521343333323234232223322324452453244544333323222532324222233322422322333333334323334253444532242222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass96 : PLift (vtest6 201366592 256 4096 precision96 = true) := ⟨by decide +kernel⟩
private theorem block96 : Covers 201366592 203463744 :=
  covers_six 201366592 256 4096 precision96 (by decide) (by decide) pass96.down

private def precision97 : ℕ := 0x4423353323432323425222333234234344234423332423342234233332233532213221424434224223345223333432322344222422423332243343232532346322323322323342222223334422254433236252223342234244434232435345322342224242323327333322244423253433343333337222324333323323243433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass97 : PLift (vtest6 203463744 256 4096 precision97 = true) := ⟨by decide +kernel⟩
private theorem block97 : Covers 203463744 205560896 :=
  covers_six 203463744 256 4096 precision97 (by decide) (by decide) pass97.down

private def precision98 : ℕ := 0x3323334233353232543522332343233422324533433343445222343433422543333222333425334423132232444535343453426462523233323123333233625234343233234452334353454323222242923234233323233242463624322234334223233366133233432624453234433222233324353323334342323333422825
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass98 : PLift (vtest6 205560896 256 4096 precision98 = true) := ⟨by decide +kernel⟩
private theorem block98 : Covers 205560896 207658048 :=
  covers_six 205560896 256 4096 precision98 (by decide) (by decide) pass98.down

private def precision99 : ℕ := 0x3343323224433222425322231333323135423222623333332333324244235323355313431332235226514332433343343332234444342333352244432263342422452232223224251323423234321334433342442434423323424272253353335242322524423463423343323243222223334313332333313224323232434244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass99 : PLift (vtest6 207658048 256 4096 precision99 = true) := ⟨by decide +kernel⟩
private theorem block99 : Covers 207658048 209755200 :=
  covers_six 207658048 256 4096 precision99 (by decide) (by decide) pass99.down

private def precision100 : ℕ := 0x3222641245232242235243332253253322325244332235433342543232423343245223244223242222322333344424224342233324332242143333333332224323333333665225232433523224352533222332332453643323333423722323234335574362332233432234232354634445373363422333233452333242443354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass100 : PLift (vtest6 209755200 256 4096 precision100 = true) := ⟨by decide +kernel⟩
private theorem block100 : Covers 209755200 211852352 :=
  covers_six 209755200 256 4096 precision100 (by decide) (by decide) pass100.down

private def precision101 : ℕ := 0x3333323622437342323333224323433434443252633333532434213342323524436332333524244523234443244332433424333532434334443235343332233243443333253323327734353333322323243235222123332224335244354233423252223243353433334222343132443332323223272233223436353362225343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass101 : PLift (vtest6 211852352 256 4096 precision101 = true) := ⟨by decide +kernel⟩
private theorem block101 : Covers 211852352 213949504 :=
  covers_six 211852352 256 4096 precision101 (by decide) (by decide) pass101.down

private def precision102 : ℕ := 0x33355232422423563252332245223233354233225353532222323342252335233323242425344133342433324335324b2223233233332532223552243544234323322442133232422532332353333425333524365334434436223442643434334323232342322288282324322342643444322343343335332333355343323443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass102 : PLift (vtest6 213949504 256 4096 precision102 = true) := ⟨by decide +kernel⟩
private theorem block102 : Covers 213949504 216046656 :=
  covers_six 213949504 256 4096 precision102 (by decide) (by decide) pass102.down

private def precision103 : ℕ := 0x4224132442233314342332342336433432322213244543223334322235423522237224222521335222542245333345232323424356234422243223243333522122323225332132243233213233423323434332243345332342533344434435342324423444333232442532253323323353134233243337253323332222533464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass103 : PLift (vtest6 216046656 256 4096 precision103 = true) := ⟨by decide +kernel⟩
private theorem block103 : Covers 216046656 218143808 :=
  covers_six 216046656 256 4096 precision103 (by decide) (by decide) pass103.down

private def precision104 : ℕ := 0x3422322435224732232355333432335423233534423353442323343222435423322233253223223535434535223233443323233534434222552452232334332433532233353642332444334542354233333323246343363522233353223436343322326432323333524233335443244362324462433332225233243456223233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass104 : PLift (vtest6 218143808 256 4096 precision104 = true) := ⟨by decide +kernel⟩
private theorem block104 : Covers 218143808 220240960 :=
  covers_six 218143808 256 4096 precision104 (by decide) (by decide) pass104.down

private def precision105 : ℕ := 0x2333444524234233222333322252323323333453243422224244334252473223433334233322224321223332442332233341334222324224323653544422232343532633523646223332633343453332423225324226233442243534543442332643223223227233443333444233333433433323242244343633313542333222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass105 : PLift (vtest6 220240960 256 4096 precision105 = true) := ⟨by decide +kernel⟩
private theorem block105 : Covers 220240960 222338112 :=
  covers_six 220240960 256 4096 precision105 (by decide) (by decide) pass105.down

private def precision106 : ℕ := 0x3223433353464433233233343453242353232242342444233233223233424213334243385347332334332223422322422314442234262421222323312343344535434334252343334252144234334225253425344424344432225423343313434323223342233345532223323232342323232323233323321332336223432424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass106 : PLift (vtest6 222338112 256 4096 precision106 = true) := ⟨by decide +kernel⟩
private theorem block106 : Covers 222338112 224435264 :=
  covers_six 222338112 256 4096 precision106 (by decide) (by decide) pass106.down

private def precision107 : ℕ := 0x4345232333434344233223333339232223332523223134223523443424525233223335223424134235343333233364133224343223522334223242433325434222422254253535222343443372334242333224334232534323334322421542234333442434244323223332222432433212243423363233122333342323434262
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass107 : PLift (vtest6 224435264 256 4096 precision107 = true) := ⟨by decide +kernel⟩
private theorem block107 : Covers 224435264 226532416 :=
  covers_six 224435264 256 4096 precision107 (by decide) (by decide) pass107.down

private def precision108 : ℕ := 0x4544323233232223233433135232335427323263223223432232324324333414253532545325345332544223322234232232433234444325422343233342343453232232322552224543424433242234333224335532333131224493252227243543222523543222223323535432543523233432333445324223443324432334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass108 : PLift (vtest6 226532416 256 4096 precision108 = true) := ⟨by decide +kernel⟩
private theorem block108 : Covers 226532416 228629568 :=
  covers_six 226532416 256 4096 precision108 (by decide) (by decide) pass108.down

private def precision109 : ℕ := 0x3534223423373232438633332224432323223243332312224322553632343233332435343253422423222433432343223323322243243437423333224323422474433232332334444234312321242342422332433223633226743332432434324322444433244232322432333446623443252322343233422323243223334433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass109 : PLift (vtest6 228629568 256 4096 precision109 = true) := ⟨by decide +kernel⟩
private theorem block109 : Covers 228629568 230726720 :=
  covers_six 228629568 256 4096 precision109 (by decide) (by decide) pass109.down

private def precision110 : ℕ := 0x2324333342432313222223522353232144446545233533344324345213232343334332424332224222442234235333333231233446254333354436334243433333333434232243352323342224333442543443312533523333522433332334244233332232232243344524231332333422335344362222532226534232332535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass110 : PLift (vtest6 230726720 256 4096 precision110 = true) := ⟨by decide +kernel⟩
private theorem block110 : Covers 230726720 232823872 :=
  covers_six 230726720 256 4096 precision110 (by decide) (by decide) pass110.down

private def precision111 : ℕ := 0x3235433313336212355544223422333233243243233232613333323322332332223633323433253222233242322344433333442232325443334332333223323143223253423232322333223233264222625345434335133235434245321233324412333232233213334131434442236343333224314322233323334352332523
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass111 : PLift (vtest6 232823872 256 4096 precision111 = true) := ⟨by decide +kernel⟩
private theorem block111 : Covers 232823872 234921024 :=
  covers_six 232823872 256 4096 precision111 (by decide) (by decide) pass111.down

private def precision112 : ℕ := 0x2533233452224233333225214223346642353341423223322223344332324233322333232452343444354334246334235334345232333323242433231234434534333433242333334343233333224242333322322433242343323422233435134233333155334324333342423333344142552133344433322242522442233432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass112 : PLift (vtest6 234921024 256 4096 precision112 = true) := ⟨by decide +kernel⟩
private theorem block112 : Covers 234921024 237018176 :=
  covers_six 234921024 256 4096 precision112 (by decide) (by decide) pass112.down

private def precision113 : ℕ := 0x3444353652432333524223332532322535324432332224232622232442523224233523322223123332224424225225343253343253232422223123234333334332342432333234324233354342247433223333543443254523223612324453353234212324334323533563212332422232454323733332345332223234322544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass113 : PLift (vtest6 237018176 256 4096 precision113 = true) := ⟨by decide +kernel⟩
private theorem block113 : Covers 237018176 239115328 :=
  covers_six 237018176 256 4096 precision113 (by decide) (by decide) pass113.down

private def precision114 : ℕ := 0x2433523352432335222225234224343454334533222423212333343244234234435232623341434262633333236333345622332443543343333382333234443444453233422443222324244152525623432444544223323324242224222252232243333323242242433343234232242252533343624352244434535233333332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass114 : PLift (vtest6 239115328 256 4096 precision114 = true) := ⟨by decide +kernel⟩
private theorem block114 : Covers 239115328 241212480 :=
  covers_six 239115328 256 4096 precision114 (by decide) (by decide) pass114.down

private def precision115 : ℕ := 0x4432363432343452333323234333334634243232342362334333333323242434313433244322453242342234432222723222235233343542443421322342323325433424234345343422433422534212324442332324362535222332422334523335333323223336232222424445343223223232243342233532222534343232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass115 : PLift (vtest6 241212480 256 4096 precision115 = true) := ⟨by decide +kernel⟩
private theorem block115 : Covers 241212480 243309632 :=
  covers_six 241212480 256 4096 precision115 (by decide) (by decide) pass115.down

private def precision116 : ℕ := 0x2354345244223232333833323233234333344123443334343443222234444323423244632426565233333224233332423332333213423323443233334543633a24335223241332423243223223134233243253323232323222225423344222233433343225322233122536423324542432243432532544334443244233452334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass116 : PLift (vtest6 243309632 256 4096 precision116 = true) := ⟨by decide +kernel⟩
private theorem block116 : Covers 243309632 245406784 :=
  covers_six 243309632 256 4096 precision116 (by decide) (by decide) pass116.down

private def precision117 : ℕ := 0x2323535333532424332322336342223352233535252422353323122475233233543533322235231222321323334323232433353244322222333444323323233324323444343333422323223223233322324433522343343333223347424222524337243233332524322324332324427332323345213353354332434232242323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass117 : PLift (vtest6 245406784 256 4096 precision117 = true) := ⟨by decide +kernel⟩
private theorem block117 : Covers 245406784 247503936 :=
  covers_six 245406784 256 4096 precision117 (by decide) (by decide) pass117.down

private def precision118 : ℕ := 0x2232323443242233332232334342322552322452223333236544354332332322322333323136444324334423343224232223422322455263322334232333222341332352323222333222263254223334322333343233332234225243336233342353523543432223243222443332223432335432334333553455223323432323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass118 : PLift (vtest6 247503936 256 4096 precision118 = true) := ⟨by decide +kernel⟩
private theorem block118 : Covers 247503936 249601088 :=
  covers_six 247503936 256 4096 precision118 (by decide) (by decide) pass118.down

private def precision119 : ℕ := 0x3244264366232122443232434243352222344534223242343231344233242363223134632332233234423522362242242323433323433422224454325634333333333343241233324332333222323342224332254343243322245333334423333332232451424443226362423233442223333353223434222434344473223232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass119 : PLift (vtest6 249601088 256 4096 precision119 = true) := ⟨by decide +kernel⟩
private theorem block119 : Covers 249601088 251698240 :=
  covers_six 249601088 256 4096 precision119 (by decide) (by decide) pass119.down

private def precision120 : ℕ := 0x4322433523543344222344333323234433423832435326233231323335232334333243333233163334423431234452543231357553424533232443221434332323432534324422332343322432332232232423433233423333533442222234332221323452323342422533222223243122244243222322434544242225423534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass120 : PLift (vtest6 251698240 256 4096 precision120 = true) := ⟨by decide +kernel⟩
private theorem block120 : Covers 251698240 253795392 :=
  covers_six 251698240 256 4096 precision120 (by decide) (by decide) pass120.down

private def precision121 : ℕ := 0x2332423322332263323323332443233312242224322432234333442333223434332222334432454443432222424224272324232223442342243332644312322332232226623335423124422242244322442253532232232223242242444243652333123232234333334233441253543342323633334243222342231432444232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass121 : PLift (vtest6 253795392 256 4096 precision121 = true) := ⟨by decide +kernel⟩
private theorem block121 : Covers 253795392 255892544 :=
  covers_six 253795392 256 4096 precision121 (by decide) (by decide) pass121.down

private def precision122 : ℕ := 0x2333233234433233252243244223333434324332333234342343333233335342243234243232523233454232333433234233432243323346522233143233434334352552333242542361364234422834533331343342342522425322222532564323374144212433333453334331355422443323334443254242432332222223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass122 : PLift (vtest6 255892544 256 4096 precision122 = true) := ⟨by decide +kernel⟩
private theorem block122 : Covers 255892544 257989696 :=
  covers_six 255892544 256 4096 precision122 (by decide) (by decide) pass122.down

private def precision123 : ℕ := 0x2222235232432533324334523232223323322436423533423324233442422434334332324344335442232332332233236222322545353332333233432333235243343233222342434432415333244233223333233341425352344333363255522822333433432322533432233325536223342424333523242553223335223224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass123 : PLift (vtest6 257989696 256 4096 precision123 = true) := ⟨by decide +kernel⟩
private theorem block123 : Covers 257989696 260086848 :=
  covers_six 257989696 256 4096 precision123 (by decide) (by decide) pass123.down

private def precision124 : ℕ := 0x3234235323225432452554241332352323222123433322333423552534228323423423422324324233332242212132333352435522214222543153343232325623322213322224424233423263223333243232343452375223342233222223523344233232422233232432334422242346333543244315343334232243332342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass124 : PLift (vtest6 260086848 256 4096 precision124 = true) := ⟨by decide +kernel⟩
private theorem block124 : Covers 260086848 262184000 :=
  covers_six 260086848 256 4096 precision124 (by decide) (by decide) pass124.down

private def precision125 : ℕ := 0x4353452332333442333362332342743242342443253545222123347344233342322242243423432543234333433255342532222223333524223335534351324463332332344222234223322224255234332332234233234324333353253432432233332423332343323323323222328334343323333423333334426513453243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass125 : PLift (vtest6 262184000 256 4096 precision125 = true) := ⟨by decide +kernel⟩
private theorem block125 : Covers 262184000 264281152 :=
  covers_six 262184000 256 4096 precision125 (by decide) (by decide) pass125.down

private def precision126 : ℕ := 0x3336534333332333243543242324425222433344212333222343324225364373123344324533622232122254352433633421224332424423333332423243235322333333452323244435326333233433342443443644332532324233323333233242334222335333233253324333333243342533342343224333345225356429
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass126 : PLift (vtest6 264281152 256 4096 precision126 = true) := ⟨by decide +kernel⟩
private theorem block126 : Covers 264281152 266378304 :=
  covers_six 264281152 256 4096 precision126 (by decide) (by decide) pass126.down

private def precision127 : ℕ := 0x3324443324322333322322425233426334123424233223433242133444325154343224422312243324322233343312222443223323432333233232342434323332324434333342433334223521323323323423222242322662233435223243343343342526423234132332233525333234323432224232323323252633332433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass127 : PLift (vtest6 266378304 256 4096 precision127 = true) := ⟨by decide +kernel⟩
private theorem block127 : Covers 266378304 268475456 :=
  covers_six 266378304 256 4096 precision127 (by decide) (by decide) pass127.down

private def precision128 : ℕ := 0x3232322634233333434253523333233234532423252254342223233324235443223342232433322323223343412331523224333342332423274321324245243322452334633244325223283342235322324722234234352362413432552344333544553325223432333324342233432144433622322343363233323222432423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass128 : PLift (vtest6 268475456 256 4096 precision128 = true) := ⟨by decide +kernel⟩
private theorem block128 : Covers 268475456 270572608 :=
  covers_six 268475456 256 4096 precision128 (by decide) (by decide) pass128.down

private def precision129 : ℕ := 0x2333232353223423335432334342343334322432573532434332312233345223233335225245232323433242524222333422422352442343537634334323312133244343233332543323742233325633236323262532322233432222425254534332343214221373233254224422321343432232322433324255525444332325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass129 : PLift (vtest6 270572608 256 4096 precision129 = true) := ⟨by decide +kernel⟩
private theorem block129 : Covers 270572608 272669760 :=
  covers_six 270572608 256 4096 precision129 (by decide) (by decide) pass129.down

private def precision130 : ℕ := 0x5434223222222234241424632324333453345356353623222323232423223443342223344223322443343222533322223222334335533323242442343424225323334234335342322313344352442342442334342422423442323223323243233243433343322323322253337242243232221333353324343434263244232443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass130 : PLift (vtest6 272669760 256 4096 precision130 = true) := ⟨by decide +kernel⟩
private theorem block130 : Covers 272669760 274766912 :=
  covers_six 272669760 256 4096 precision130 (by decide) (by decide) pass130.down

private def precision131 : ℕ := 0x2334525432335542223222222524433374367433123344325334326332354522444623422432323453333454324332633343433242332532323234423235343323334233432123534332423434323443223334242324362223222543322333323844333223234223323324323333322433353334432233532235243212244322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass131 : PLift (vtest6 274766912 256 4096 precision131 = true) := ⟨by decide +kernel⟩
private theorem block131 : Covers 274766912 276864064 :=
  covers_six 274766912 256 4096 precision131 (by decide) (by decide) pass131.down

private def precision132 : ℕ := 0x2363322354434245422232332223332332323463333232323422352233322422335242422334325233365253234532442222314223324232334342432343335332335234463333423222232443424342334342222323333223335236546335312242333626236338233533325324253325332553533423423332433243323223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass132 : PLift (vtest6 276864064 256 4096 precision132 = true) := ⟨by decide +kernel⟩
private theorem block132 : Covers 276864064 278961216 :=
  covers_six 276864064 256 4096 precision132 (by decide) (by decide) pass132.down

private def precision133 : ℕ := 0x3222242232232622232332435224234332242434543323344312453343342362332322254232333332343346432334322343334333342233223323342352555752323344223222332333422333245534333332211234252824332333233344222623633243333432333343431323223322334322333533332334332222323222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass133 : PLift (vtest6 278961216 256 4096 precision133 = true) := ⟨by decide +kernel⟩
private theorem block133 : Covers 278961216 281058368 :=
  covers_six 278961216 256 4096 precision133 (by decide) (by decide) pass133.down

private def precision134 : ℕ := 0x4232214333343346443232332343433522336225353344525334442444322422322223242223333432223343333332233464434322433342343232322424533422122412453224323353322343333243223127225451322323336323335334352522322343325523343334427224233322322533324323234223322234333224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass134 : PLift (vtest6 281058368 256 4096 precision134 = true) := ⟨by decide +kernel⟩
private theorem block134 : Covers 281058368 283155520 :=
  covers_six 281058368 256 4096 precision134 (by decide) (by decide) pass134.down

private def precision135 : ℕ := 0x3363333224332323243333324332252336333352331352652233233223534335443242223232233325443253253244426432344342242333533423441244222423332223523345523242332442333323233462344232342622233322332344332324534232323222335242333334333233235233322533332364435223234243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass135 : PLift (vtest6 283155520 256 4096 precision135 = true) := ⟨by decide +kernel⟩
private theorem block135 : Covers 283155520 285252672 :=
  covers_six 283155520 256 4096 precision135 (by decide) (by decide) pass135.down

private def precision136 : ℕ := 0x34333234223533332424322325322223333224423446334332342223223243623222524423332323243223443234332332342353234324212332223423234333234223413223423222332632222a3324225442332343432334533324345363123532414325233132433213533221123333263233422342343432223333225532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass136 : PLift (vtest6 285252672 256 4096 precision136 = true) := ⟨by decide +kernel⟩
private theorem block136 : Covers 285252672 287349824 :=
  covers_six 285252672 256 4096 precision136 (by decide) (by decide) pass136.down

private def precision137 : ℕ := 0x3232356423342323432633332422422323324444332343562332233342334424444335243343225664243431333253346223342333221434334223253423254353653323333223244232443234333433532363324423332222223323322322321552323222143342332243322424532324312322442231333442433534241534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass137 : PLift (vtest6 287349824 256 4096 precision137 = true) := ⟨by decide +kernel⟩
private theorem block137 : Covers 287349824 289446976 :=
  covers_six 287349824 256 4096 precision137 (by decide) (by decide) pass137.down

private def precision138 : ℕ := 0x3223233444273522413224352324345424433333342543224433433243443332333243243332323334445232344324332443221522423222242431224242242234243324342343323334344344333223242322234344232333233334232243233333263234353434442332333333542433234222224323322322324322232334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass138 : PLift (vtest6 289446976 256 4096 precision138 = true) := ⟨by decide +kernel⟩
private theorem block138 : Covers 289446976 291544128 :=
  covers_six 289446976 256 4096 precision138 (by decide) (by decide) pass138.down

private def precision139 : ℕ := 0x2335312444333262142222452324222342233254433323432233433523332324212333233313232322252436212241223333333323334443234433223533243231342432433323432233342423125433323232331432423224533325422322523423232243323233344231213233432323463451334422234432226344335743
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass139 : PLift (vtest6 291544128 256 4096 precision139 = true) := ⟨by decide +kernel⟩
private theorem block139 : Covers 291544128 293641280 :=
  covers_six 291544128 256 4096 precision139 (by decide) (by decide) pass139.down

private def precision140 : ℕ := 0x2523325234432334223243233314542422433443233323454433323332422222533336232336322515434333323223221444323344223424322334222343233223332354243323332344224342222233242422436243321422433242423335232223323322434322423245433363233233433322344435334326323244433232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass140 : PLift (vtest6 293641280 256 4096 precision140 = true) := ⟨by decide +kernel⟩
private theorem block140 : Covers 293641280 295738432 :=
  covers_six 293641280 256 4096 precision140 (by decide) (by decide) pass140.down

private def precision141 : ℕ := 0x5323322355342324324244342322242342233722235342354335442333323742332232333325333542232223333333383422223332322334343334422312354543323133522324242234222343344333343433233223623233233342222233223322233643222242321343443333424233342453334423233233343433524534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass141 : PLift (vtest6 295738432 256 4096 precision141 = true) := ⟨by decide +kernel⟩
private theorem block141 : Covers 295738432 297835584 :=
  covers_six 295738432 256 4096 precision141 (by decide) (by decide) pass141.down

private def precision142 : ℕ := 0x4332432423331143332334323333423433423544143344233433323232343353154424323233424334534226343132334425334322324532333323233322343233443423423334245424433332223432532232232344232535425434334323352332432333233433172324333323333233343432432255343232533226423233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass142 : PLift (vtest6 297835584 256 4096 precision142 = true) := ⟨by decide +kernel⟩
private theorem block142 : Covers 297835584 299932736 :=
  covers_six 297835584 256 4096 precision142 (by decide) (by decide) pass142.down

private def precision143 : ℕ := 0x3223432323523324334343531431223334423232342322213253222322342344332353343253332435533452233354333432322322333422623354232322241532242232332322433432232424223233441332624234333431332422362421344334222222333363223333233233323622323432443323332234445543322112
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass143 : PLift (vtest6 299932736 256 4096 precision143 = true) := ⟨by decide +kernel⟩
private theorem block143 : Covers 299932736 302029888 :=
  covers_six 299932736 256 4096 precision143 (by decide) (by decide) pass143.down

private def precision144 : ℕ := 0x2233453313223233332534232363335232332343323333241233233263323432233221343522552234424243234233252443232323314242332243223363243334222333244342223532323222343243523324543332332233562233243442322325334624322423222343332333336235322234332323324234323355224242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass144 : PLift (vtest6 302029888 256 4096 precision144 = true) := ⟨by decide +kernel⟩
private theorem block144 : Covers 302029888 304127040 :=
  covers_six 302029888 256 4096 precision144 (by decide) (by decide) pass144.down

private def precision145 : ℕ := 0x3533412324223332253332232343545623332225222234322344443423222631334234434313233322433432232223422223222352343433534443252344432344242133362433253442522234311233235343333242434322333234332233234223444224223325325326322352433243634323234332232224323343342333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass145 : PLift (vtest6 304127040 256 4096 precision145 = true) := ⟨by decide +kernel⟩
private theorem block145 : Covers 304127040 306224192 :=
  covers_six 304127040 256 4096 precision145 (by decide) (by decide) pass145.down

private def precision146 : ℕ := 0x4232433333443323422433424223323322232423332232351742232433333226334543462423422234624323335443422433243353433322333352222332244333323243332333333244333423223223231432213332732334433442435222424222422232333365322333253334233232226226332432222444422232412254
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass146 : PLift (vtest6 306224192 256 4096 precision146 = true) := ⟨by decide +kernel⟩
private theorem block146 : Covers 306224192 308321344 :=
  covers_six 306224192 256 4096 precision146 (by decide) (by decide) pass146.down

private def precision147 : ℕ := 0x3243232542335432213333232364324332433442324524445333462323232333323232333324226442332333332524225532332123432342333342422422433335443324234423353424434322442322224423332242433222252423333333223354223243452323342435233434323232333322322322444353433426313243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass147 : PLift (vtest6 308321344 256 4096 precision147 = true) := ⟨by decide +kernel⟩
private theorem block147 : Covers 308321344 310418496 :=
  covers_six 308321344 256 4096 precision147 (by decide) (by decide) pass147.down

private def precision148 : ℕ := 0x3233245222344312233343333233232332443222322233323435333222334424342422324444263224232333342322342533253333332332255453223332223235433233343233343324343422432334253232442552423332423232444314243544223343322322223432332242123341233232443343323432341325233442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass148 : PLift (vtest6 310418496 256 4096 precision148 = true) := ⟨by decide +kernel⟩
private theorem block148 : Covers 310418496 312515648 :=
  covers_six 310418496 256 4096 precision148 (by decide) (by decide) pass148.down

private def precision149 : ℕ := 0x3223344223336443325233523334332442243262332454434233423332522322222334333344672233333332263334524332222322342323424433334324235433323336334243232235333322424222333222353343323333553242353232324232323535343342422423412342243334422323322335323222332323222433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass149 : PLift (vtest6 312515648 256 4096 precision149 = true) := ⟨by decide +kernel⟩
private theorem block149 : Covers 312515648 314612800 :=
  covers_six 312515648 256 4096 precision149 (by decide) (by decide) pass149.down

private def precision150 : ℕ := 0x4242372426233322313222323252243333233335333533323424334334322332524345343322352342353343434224532322444326232334232253432323322435323436332242332334522434242342425342254343532435352243343524237232323223243333252333333426244253333222532532332224352322422223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass150 : PLift (vtest6 314612800 256 4096 precision150 = true) := ⟨by decide +kernel⟩
private theorem block150 : Covers 314612800 316709952 :=
  covers_six 314612800 256 4096 precision150 (by decide) (by decide) pass150.down

private def precision151 : ℕ := 0x3274313524332332235223322244323322323332322344323562333422322532322243532343243432245243342432345432222544133333232324222233243233324322233342353242433333533223432433453423332542451533323322443342334333421242123223333232132143322433324333335333223343324233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass151 : PLift (vtest6 316709952 256 4096 precision151 = true) := ⟨by decide +kernel⟩
private theorem block151 : Covers 316709952 318807104 :=
  covers_six 316709952 256 4096 precision151 (by decide) (by decide) pass151.down

private def precision152 : ℕ := 0x4243333343233231353432234543323624343252723443333534443223432423233323333223234333333323224433333242432322343453354434223423223435322323224322354333353251222424432333242435223334334422334323222232232333232432733442332223323244554236622252423434323232324343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass152 : PLift (vtest6 318807104 256 4096 precision152 = true) := ⟨by decide +kernel⟩
private theorem block152 : Covers 318807104 320904256 :=
  covers_six 318807104 256 4096 precision152 (by decide) (by decide) pass152.down

private def precision153 : ℕ := 0x3234232242333323333224634333322274233224343322421333333224442534223243363242344534422323343332254234453222413333333352336333422334323343132123342124333342234532222425443323352322455223325222223233235433333325122343233433222223523443332365334433332333244233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass153 : PLift (vtest6 320904256 256 4096 precision153 = true) := ⟨by decide +kernel⟩
private theorem block153 : Covers 320904256 323001408 :=
  covers_six 320904256 256 4096 precision153 (by decide) (by decide) pass153.down

private def precision154 : ℕ := 0x3433222662244422333423434464452232423253552412434422233332232244124458332333331323344353333345223223433454332332322334332722344322333322652143323343322432332362333334233236222444323333243343325222224233424344323353456223432524342335333453431322224232323334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass154 : PLift (vtest6 323001408 256 4096 precision154 = true) := ⟨by decide +kernel⟩
private theorem block154 : Covers 323001408 325098560 :=
  covers_six 323001408 256 4096 precision154 (by decide) (by decide) pass154.down

private def precision155 : ℕ := 0x4433434323242343442235323442323337343342332322243724262343343323232325315335511543334322332423333435344435422522323324223333234233432313242224323233224224323233323236412522432343132323432134342434233222336352233534536333335253332322233234342322445233226363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass155 : PLift (vtest6 325098560 256 4096 precision155 = true) := ⟨by decide +kernel⟩
private theorem block155 : Covers 325098560 327195712 :=
  covers_six 325098560 256 4096 precision155 (by decide) (by decide) pass155.down

private def precision156 : ℕ := 0x4323522332233224332343334422442243423332332422433323363333224233432423342523434342332363323323422243322223335323442232335444243233432414434224322345323233324233143343343223323325243522422522225233323432552452272433232432424132222221232433232525422332453421
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass156 : PLift (vtest6 327195712 256 4096 precision156 = true) := ⟨by decide +kernel⟩
private theorem block156 : Covers 327195712 329292864 :=
  covers_six 327195712 256 4096 precision156 (by decide) (by decide) pass156.down

private def precision157 : ℕ := 0x2343343332414324342222432231124432244334345342333322423253323335332343323333323337432253342433233332223222223233244323343312325833322332471243432234432243623224224534923346234335433353224231633454333453243333332333234442333512243532324434322332232333323212
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass157 : PLift (vtest6 329292864 256 4096 precision157 = true) := ⟨by decide +kernel⟩
private theorem block157 : Covers 329292864 331390016 :=
  covers_six 329292864 256 4096 precision157 (by decide) (by decide) pass157.down

private def precision158 : ℕ := 0x5353333732434332353423434633435333223233224342635424233423423232342543222545343436432323342234433533352236234342235333224323533122324323654226434353243442435531334122345353421242322423255334223232244333154333333333253444225333463343333222223232434354333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass158 : PLift (vtest6 331390016 256 4096 precision158 = true) := ⟨by decide +kernel⟩
private theorem block158 : Covers 331390016 333487168 :=
  covers_six 331390016 256 4096 precision158 (by decide) (by decide) pass158.down

private def precision159 : ℕ := 0x3332353322324425523343323533463335324223322435232422435242243242336332736334454324424363422234242343334243635222323332334433335334243242213343232333412533422543233223242344233443532421355432225333333323232322323232442432423443736424243343432333352334234233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass159 : PLift (vtest6 333487168 256 4096 precision159 = true) := ⟨by decide +kernel⟩
private theorem block159 : Covers 333487168 335584320 :=
  covers_six 333487168 256 4096 precision159 (by decide) (by decide) pass159.down

private def precision160 : ℕ := 0x2342322433223235433342323352334233442454332234342333534552222333353443333474333232552232624325343233323323332431231432343223334337343344313533242243522242513351425243233334622333222245323332335224244343233414252332223334233522224233244433522322313323233526
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass160 : PLift (vtest6 335584320 256 4096 precision160 = true) := ⟨by decide +kernel⟩
private theorem block160 : Covers 335584320 337681472 :=
  covers_six 335584320 256 4096 precision160 (by decide) (by decide) pass160.down

private def precision161 : ℕ := 0x4333333544345343234133243332233233433222432522434632354333422423342352124234322333232234423335212526133323532234424344233332332334433434453444522335232225332355533234264533433253323354333345232231222332322334333243224242223443424432222433246263433235435233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass161 : PLift (vtest6 337681472 256 4096 precision161 = true) := ⟨by decide +kernel⟩
private theorem block161 : Covers 337681472 339778624 :=
  covers_six 337681472 256 4096 precision161 (by decide) (by decide) pass161.down

private def precision162 : ℕ := 0x3532434333233533544232244422122422223323273422422222343233443144224332323244353322442333333224353423325322462344343435342323334222213232223352432232552323444434243333353223252324443232325234413363424233262234232263355323522552132221333332233435433227434453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass162 : PLift (vtest6 339778624 256 4096 precision162 = true) := ⟨by decide +kernel⟩
private theorem block162 : Covers 339778624 341875776 :=
  covers_six 339778624 256 4096 precision162 (by decide) (by decide) pass162.down

private def precision163 : ℕ := 0x3433342323533343234343332434253322323243422232212223533423324233332354235732223433324242443239222234333223333323322433333346323235233342233332334223324234342323642433233326225253642222325323323333355432332222432434242434243322234352224233332343474433435244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass163 : PLift (vtest6 341875776 256 4096 precision163 = true) := ⟨by decide +kernel⟩
private theorem block163 : Covers 341875776 343972928 :=
  covers_six 341875776 256 4096 precision163 (by decide) (by decide) pass163.down

private def precision164 : ℕ := 0x2322323333232334323433242225532522254423223224332322225343321532133343222443732263134252432343242322344333523323435254232322344232734324322424322233323332523335332243253244333325333222343433164224333323213334234223324233234254253243322342322433346423343442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass164 : PLift (vtest6 343972928 256 4096 precision164 = true) := ⟨by decide +kernel⟩
private theorem block164 : Covers 343972928 346070080 :=
  covers_six 343972928 256 4096 precision164 (by decide) (by decide) pass164.down

private def precision165 : ℕ := 0x4443433442334342324434343322342433335223321222222352344233223224433333356244232523432554435324232343242242434242443443323223333223333323241234343342323334233333243433434223335433252254335334223424433334432224334424322433232442343233324325324243444323252332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass165 : PLift (vtest6 346070080 256 4096 precision165 = true) := ⟨by decide +kernel⟩
private theorem block165 : Covers 346070080 348167232 :=
  covers_six 346070080 256 4096 precision165 (by decide) (by decide) pass165.down

private def precision166 : ℕ := 0x2334323362223433353332344262433243222333235442352433323224344523342233236323325322343333243234222333344233533253423554232233323315433432345423422242244332233342243333242434433337433223334451332244453353422333433533342224335543442332622434333423323143325325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass166 : PLift (vtest6 348167232 256 4096 precision166 = true) := ⟨by decide +kernel⟩
private theorem block166 : Covers 348167232 350264384 :=
  covers_six 348167232 256 4096 precision166 (by decide) (by decide) pass166.down

private def precision167 : ℕ := 0x3333335324242243422524224242333234452311333323233312326332435222523322325335333333134334252342422323444323224344252632233473243323322243235333234653223343233423323123244143132432433332323342225423322414313423232353433335232243323133225333322344332233334224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass167 : PLift (vtest6 350264384 256 4096 precision167 = true) := ⟨by decide +kernel⟩
private theorem block167 : Covers 350264384 352361536 :=
  covers_six 350264384 256 4096 precision167 (by decide) (by decide) pass167.down

private def precision168 : ℕ := 0x4333233353433423433523234442242234422332343224233342234432223332332333425334332633223431233243445322243212354425343233323243534535323442223522233232333324144223254263443363333322331334334423324333434524262434534345522342482244222222242233325322432223224224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass168 : PLift (vtest6 352361536 256 4096 precision168 = true) := ⟨by decide +kernel⟩
private theorem block168 : Covers 352361536 354458688 :=
  covers_six 352361536 256 4096 precision168 (by decide) (by decide) pass168.down

private def precision169 : ℕ := 0x3334241333483234314322442233365222433322224224342234333142242312423352433343332123344333432333252434231334433432243233223334452233322323544442223343642322323334234334345232223323654242233343232432534353345323333234342342354433362322243433342244432342333322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass169 : PLift (vtest6 354458688 256 4096 precision169 = true) := ⟨by decide +kernel⟩
private theorem block169 : Covers 354458688 356555840 :=
  covers_six 354458688 256 4096 precision169 (by decide) (by decide) pass169.down

private def precision170 : ℕ := 0x2242344334232343332324223342354325425332333332441233453343321342432353454323222342642352353232323255333222324232333433232434232232314334333224242335333232433452332324224333443424324333322322352433232444422224422352344263323122327345253222233322352261343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass170 : PLift (vtest6 356555840 256 4096 precision170 = true) := ⟨by decide +kernel⟩
private theorem block170 : Covers 356555840 358652992 :=
  covers_six 356555840 256 4096 precision170 (by decide) (by decide) pass170.down

private def precision171 : ℕ := 0x3345443334333333232643243333332423243222234343333432323442332343443433222332332222423343356553433333433333232553353322232331352346672243545232227333332343344432244453352254122333223433233233323322342332343723535322323443433433342332325423343443233224525343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass171 : PLift (vtest6 358652992 256 4096 precision171 = true) := ⟨by decide +kernel⟩
private theorem block171 : Covers 358652992 360750144 :=
  covers_six 358652992 256 4096 precision171 (by decide) (by decide) pass171.down

private def precision172 : ℕ := 0x2332435235225553332222243333425246233233223333323322453334227433353342432435323223242333344524234323332212323233421334333255324533345323324233451322425333321432534344332233433323333324353243342243332363347323432334553532244342234333323232323343636342423333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass172 : PLift (vtest6 360750144 256 4096 precision172 = true) := ⟨by decide +kernel⟩
private theorem block172 : Covers 360750144 362847296 :=
  covers_six 360750144 256 4096 precision172 (by decide) (by decide) pass172.down

private def precision173 : ℕ := 0x4324232332226332222333622735243223322333422222333332334333552443432243222242223223424322324334234343233343245213325333234223413323233332234323333233524332442343222424532643233233314224432354253443336223332533133323525223224433342323322232232234343253345323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass173 : PLift (vtest6 362847296 256 4096 precision173 = true) := ⟨by decide +kernel⟩
private theorem block173 : Covers 362847296 364944448 :=
  covers_six 362847296 256 4096 precision173 (by decide) (by decide) pass173.down

private def precision174 : ℕ := 0x5443433422333252223523323332243233243434335122322244322234333543324243422235222522253242654524263432252243333234344135224222354223222424433434444234233342442232233323434323233331324232222248262333232442312243433222333323135435331223342532222363434234333522
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass174 : PLift (vtest6 364944448 256 4096 precision174 = true) := ⟨by decide +kernel⟩
private theorem block174 : Covers 364944448 367041600 :=
  covers_six 364944448 256 4096 precision174 (by decide) (by decide) pass174.down

private def precision175 : ℕ := 0x2332332265322333222333222233423334342223323532633223252342352455424344223224632433275423423332336444322243324343334333425233333232434323422233243234335232245324322332343353442243232425222253434333332524422322223233232122422223343323132383523333335254353233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass175 : PLift (vtest6 367041600 256 4096 precision175 = true) := ⟨by decide +kernel⟩
private theorem block175 : Covers 367041600 369138752 :=
  covers_six 367041600 256 4096 precision175 (by decide) (by decide) pass175.down

private def precision176 : ℕ := 0x2442423322323322333434233544444345423343233432245332431223223415334232234442532343214422242233753333233434352243133233534334223454333333322223343223344222222232342243232343333321323333433334132323432323124235433433433545323243224333436123433333333234533435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass176 : PLift (vtest6 369138752 256 4096 precision176 = true) := ⟨by decide +kernel⟩
private theorem block176 : Covers 369138752 371235904 :=
  covers_six 369138752 256 4096 precision176 (by decide) (by decide) pass176.down

private def precision177 : ℕ := 0x3533466244426224322336233347332334443242434322233433233245222343643212323226225252232343345324342343322424242222352615242355333322272223222232442242332323325425223233355322233334332333232422432233143332332233434433223413333332412323242323334422553253335444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass177 : PLift (vtest6 371235904 256 4096 precision177 = true) := ⟨by decide +kernel⟩
private theorem block177 : Covers 371235904 373333056 :=
  covers_six 371235904 256 4096 precision177 (by decide) (by decide) pass177.down

private def precision178 : ℕ := 0x4432334334323733343243222622224244444143343353224323223233334442334233324233413324234443234252423324222325422452233423243433352433334424532243634243443446446342523433243333132262425422233333322222222432232243344322343533322233323444235443232312642232333543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass178 : PLift (vtest6 373333056 256 4096 precision178 = true) := ⟨by decide +kernel⟩
private theorem block178 : Covers 373333056 375430208 :=
  covers_six 373333056 256 4096 precision178 (by decide) (by decide) pass178.down

private def precision179 : ℕ := 0x2325253445432534433123231345345632442323332223333334233622532233253233233324234353222313332342433244322253224543222353224424423444333243321622433432335333232332433452322423323333242332233328434535322322322323244734442223233332234233322243442433232323343444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass179 : PLift (vtest6 375430208 256 4096 precision179 = true) := ⟨by decide +kernel⟩
private theorem block179 : Covers 375430208 377527360 :=
  covers_six 375430208 256 4096 precision179 (by decide) (by decide) pass179.down

private def precision180 : ℕ := 0x3523421332235223334334233234233334423153723234222343233523233222245434374353534265232241253333334343333323453333633534223122632233542232223333345424332333553332542423343233232322325263322324323434322444522225343223332223233232331354343334231231333233322333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass180 : PLift (vtest6 377527360 256 4096 precision180 = true) := ⟨by decide +kernel⟩
private theorem block180 : Covers 377527360 379624512 :=
  covers_six 377527360 256 4096 precision180 (by decide) (by decide) pass180.down

private def precision181 : ℕ := 0x3332344333334223444252233424243535345432433332332333253443253316332332423233447253335434433324223342226222212522322333444252332452433432224232b23444424231733434222323332232432433343424422221334222213224242352323234254322423333223324335443633435263233223222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass181 : PLift (vtest6 379624512 256 4096 precision181 = true) := ⟨by decide +kernel⟩
private theorem block181 : Covers 379624512 381721664 :=
  covers_six 379624512 256 4096 precision181 (by decide) (by decide) pass181.down

private def precision182 : ℕ := 0x2334323143323364624343444424432342234332343234422333333542245336423432444223133235222444332332334224454244332332424344352244324333244225222222222234323222424343231342363424243243233222342514332222233224232233226322322232242353332443322343333332342534433342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass182 : PLift (vtest6 381721664 256 4096 precision182 = true) := ⟨by decide +kernel⟩
private theorem block182 : Covers 381721664 383818816 :=
  covers_six 381721664 256 4096 precision182 (by decide) (by decide) pass182.down

private def precision183 : ℕ := 0x5233243443315333553253333364524364366345342332343343243353244323224246243333345233444444124355433233432364423523544222232424344213332424235343432422335352133324453264331325442322324435334343233222434333354342432313232333344333223463353323322332143333632323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass183 : PLift (vtest6 383818816 256 4096 precision183 = true) := ⟨by decide +kernel⟩
private theorem block183 : Covers 383818816 385915968 :=
  covers_six 383818816 256 4096 precision183 (by decide) (by decide) pass183.down

private def precision184 : ℕ := 0x3242333243223333223424334424323233422322234222243234323332445323341322325344443253423332233223343522222353333233422333222543343243432343222233443341334432324331424233333633423323323244323434432244352343244472225263322444235222435333523233244433232233223232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass184 : PLift (vtest6 385915968 256 4096 precision184 = true) := ⟨by decide +kernel⟩
private theorem block184 : Covers 385915968 388013120 :=
  covers_six 385915968 256 4096 precision184 (by decide) (by decide) pass184.down

private def precision185 : ℕ := 0x3442212325223334224223245234544233244352432325633254432342343233234622433434443442332223443343223243334333214242442223423224433333243335334344233533252354434223433333332434332323342332223363333462334336422335312443242233423332336444322333224233334224332343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass185 : PLift (vtest6 388013120 256 4096 precision185 = true) := ⟨by decide +kernel⟩
private theorem block185 : Covers 388013120 390110272 :=
  covers_six 388013120 256 4096 precision185 (by decide) (by decide) pass185.down

private def precision186 : ℕ := 0x5325322245373243444432425342233342233325425253532542332234234443326364722243443243336333232333352233323253323342454352753253324333243322232324223434242473224244333224424224332263332344325222432232444332144443325633332224252453334524524244232323432333322144
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass186 : PLift (vtest6 390110272 256 4096 precision186 = true) := ⟨by decide +kernel⟩
private theorem block186 : Covers 390110272 392207424 :=
  covers_six 390110272 256 4096 precision186 (by decide) (by decide) pass186.down

private def precision187 : ℕ := 0x3234223234423253224223236323323334322323524232322332432243335333222243342234332232442325332334323621344422332343542323254232523223343322343222353322264433232223323234523441113436433343323433322333324332423223333234422224247242623332412433312722232323243424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass187 : PLift (vtest6 392207424 256 4096 precision187 = true) := ⟨by decide +kernel⟩
private theorem block187 : Covers 392207424 394304576 :=
  covers_six 392207424 256 4096 precision187 (by decide) (by decide) pass187.down

private def precision188 : ℕ := 0x3452323323224323432223234432233435344323222231234322445343342253355343322332532544327424133323474363353324324242424323433452233426432332342433364424243324244234333215334412225553244532253433243233335222433243335232332234433344333224433322323423263322323243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass188 : PLift (vtest6 394304576 256 4096 precision188 = true) := ⟨by decide +kernel⟩
private theorem block188 : Covers 394304576 396401728 :=
  covers_six 394304576 256 4096 precision188 (by decide) (by decide) pass188.down

private def precision189 : ℕ := 0x3422232424232433332265352262334422332645343222325534334233325323343132222344323323334332232325723323443425635342624433333223332323142432323422513223324223333422333335233522833423433425432333332153322333533536464334322233332212423644323173522233222452252525
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass189 : PLift (vtest6 396401728 256 4096 precision189 = true) := ⟨by decide +kernel⟩
private theorem block189 : Covers 396401728 398498880 :=
  covers_six 396401728 256 4096 precision189 (by decide) (by decide) pass189.down

private def precision190 : ℕ := 0x2322323232432443433333233332323232234442223362233353412342333334323232364282425344233342432232434231233333235245274333422232423225323333523242242222333225423272332423344543325263334334234242224323332423253332332232532452344222353422324323333322213333344332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass190 : PLift (vtest6 398498880 256 4096 precision190 = true) := ⟨by decide +kernel⟩
private theorem block190 : Covers 398498880 400596032 :=
  covers_six 398498880 256 4096 precision190 (by decide) (by decide) pass190.down

private def precision191 : ℕ := 0x4233342232244515232222275425232434223226433322232324242322233333363324472212432324332352423542523653331233521334323443425322553422322333242523243134234234373333332442342434353444453332223333333653422933223323323332333333333432323432323322363222245132225433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass191 : PLift (vtest6 400596032 256 4096 precision191 = true) := ⟨by decide +kernel⟩
private theorem block191 : Covers 400596032 402693184 :=
  covers_six 400596032 256 4096 precision191 (by decide) (by decide) pass191.down

private def precision192 : ℕ := 0x3244243432322324322343344234434322233543423413423334235262333223453262325333233334423233423313231354223232332623333223422322223243332343433224334423322233453432323543354323343334444332346342333223225622346423242223323253333323332353333344353142223322423231
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass192 : PLift (vtest6 402693184 256 4096 precision192 = true) := ⟨by decide +kernel⟩
private theorem block192 : Covers 402693184 404790336 :=
  covers_six 402693184 256 4096 precision192 (by decide) (by decide) pass192.down

private def precision193 : ℕ := 0x2233334233222223232322332353333243224333433332434232233333235343443234434343422233234222232332222433434222233444553423333343233332533433326552233233432343343442222255342333533434233332323333332332223124444424444443253133343134333423232422333342332342332343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass193 : PLift (vtest6 404790336 256 4096 precision193 = true) := ⟨by decide +kernel⟩
private theorem block193 : Covers 404790336 406887488 :=
  covers_six 404790336 256 4096 precision193 (by decide) (by decide) pass193.down

private def precision194 : ℕ := 0x5423332342324333463314223423544533242343422232235532432652234443634325332253332354433243323233274333434524323343633332333352334234333332333223454124233453335231232233262235334332244423235422343323342422342133343233232324233336433233433233423332234233344422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass194 : PLift (vtest6 406887488 256 4096 precision194 = true) := ⟨by decide +kernel⟩
private theorem block194 : Covers 406887488 408984640 :=
  covers_six 406887488 256 4096 precision194 (by decide) (by decide) pass194.down

private def precision195 : ℕ := 0x2233422333212622222242223423452344322243333323333233333233332524233232243242323233233223222235433354324736232254253233443237425232345454223474225332233242233352353344342433242222533242433213231243633323343233284436235333442242424352432322452233232343522224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass195 : PLift (vtest6 408984640 256 4096 precision195 = true) := ⟨by decide +kernel⟩
private theorem block195 : Covers 408984640 411081792 :=
  covers_six 408984640 256 4096 precision195 (by decide) (by decide) pass195.down

private def precision196 : ℕ := 0x2533232323223323333232332222434232253223232544343327331443233435535323333432224244153332424535342233425433252446333422333133522222232432423643333524333253235233342223353333424344231244445312222423453333233336334223335544243223343524334232144333452232745232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass196 : PLift (vtest6 411081792 256 4096 precision196 = true) := ⟨by decide +kernel⟩
private theorem block196 : Covers 411081792 413178944 :=
  covers_six 411081792 256 4096 precision196 (by decide) (by decide) pass196.down

private def precision197 : ℕ := 0x323333233345353432222553453423533345226244343443432324532244223422323322214435333533343262332232332244334233223222444224343223333323333342222343333242322422433332424233323b323444453254342362423233343223343333334343342343232452331343443232222552443463445421
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass197 : PLift (vtest6 413178944 256 4096 precision197 = true) := ⟨by decide +kernel⟩
private theorem block197 : Covers 413178944 415276096 :=
  covers_six 413178944 256 4096 precision197 (by decide) (by decide) pass197.down

private def precision198 : ℕ := 0x3232342422335233225224442223232425232423332353342524223242255423312324226223323344323222522432222332323332523324335326232244432432334345133344532233223212323433334323233422233223532342334335233225264422323234232232332533352332212332243322323342125552443352
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass198 : PLift (vtest6 415276096 256 4096 precision198 = true) := ⟨by decide +kernel⟩
private theorem block198 : Covers 415276096 417373248 :=
  covers_six 415276096 256 4096 precision198 (by decide) (by decide) pass198.down

private def precision199 : ℕ := 0x4433352622332253231625343234343424433343232333253124423224233434344222325223322322535423437422422222322524242342343333242272422334333332123145222344433235444324324342235565323442433212254232342334322234243333332334233223324324222354333342332442234332334623
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass199 : PLift (vtest6 417373248 256 4096 precision199 = true) := ⟨by decide +kernel⟩
private theorem block199 : Covers 417373248 419470400 :=
  covers_six 417373248 256 4096 precision199 (by decide) (by decide) pass199.down

private def precision200 : ℕ := 0x3223233323222424334342222332423433232343332233544322344553562535434223433343456433522432335222234332232222325434233322222733523533332543243323354335435262443233332345221627322456223526352333342235333333324542642342423353532223262425432223323241323333433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass200 : PLift (vtest6 419470400 256 4096 precision200 = true) := ⟨by decide +kernel⟩
private theorem block200 : Covers 419470400 421567552 :=
  covers_six 419470400 256 4096 precision200 (by decide) (by decide) pass200.down

private def precision201 : ℕ := 0x4133223333434442353552243333353333552324334427233222322332453223535353233433442343343433422362232335433354233243543322143232332543424322423322312242234343342422334412332223532243332343422443244413323332433225333332356522353332324436333232432262242242423343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass201 : PLift (vtest6 421567552 256 4096 precision201 = true) := ⟨by decide +kernel⟩
private theorem block201 : Covers 421567552 423664704 :=
  covers_six 421567552 256 4096 precision201 (by decide) (by decide) pass201.down

private def precision202 : ℕ := 0x4432633246325243233422332353322335243323534423323322533346453345442332342212424334423b22233233432432222323254233463333324434242343322143453443522232222242323333232333532222333333322342234342233333522352553233533332552321342251242362524332222343231245523333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass202 : PLift (vtest6 423664704 256 4096 precision202 = true) := ⟨by decide +kernel⟩
private theorem block202 : Covers 423664704 425761856 :=
  covers_six 423664704 256 4096 precision202 (by decide) (by decide) pass202.down

private def precision203 : ℕ := 0x3433353433323243324333424225234222443323223434335422322534523422334433322622442331424324114225342233223445342333233732332322422432142323233211554332333424324322234223531242422243322432322223423343352222334343622642233222432224335264337443322433332344233223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass203 : PLift (vtest6 425761856 256 4096 precision203 = true) := ⟨by decide +kernel⟩
private theorem block203 : Covers 425761856 427859008 :=
  covers_six 425761856 256 4096 precision203 (by decide) (by decide) pass203.down

private def precision204 : ℕ := 0x3252354233333334223234243222222313242344222423323533223532323326224342235254334522423527453333342342323424325342463623632343442242332323254223343223334444413234333343242232343233322333233432333343445243344332432224243352264353425342324342344324252324243343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass204 : PLift (vtest6 427859008 256 4096 precision204 = true) := ⟨by decide +kernel⟩
private theorem block204 : Covers 427859008 429956160 :=
  covers_six 427859008 256 4096 precision204 (by decide) (by decide) pass204.down

private def precision205 : ℕ := 0x2333332342232423223332333322322244443634333333232342422452624212322243323233433443225331223323354443443345432531433233343333235342625222223313425422334232334243233443235242322334332244423334522532353332342524323223321423344434343323323123444231133354344272
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass205 : PLift (vtest6 429956160 256 4096 precision205 = true) := ⟨by decide +kernel⟩
private theorem block205 : Covers 429956160 432053312 :=
  covers_six 429956160 256 4096 precision205 (by decide) (by decide) pass205.down

private def precision206 : ℕ := 0x3534333332263233323512223232222523643273332233235133223422422324264323339333121355466223333634424332333452322243333234333333123332753232125235322321313323232232321233422245432233512134223242334233222243325323334433223333332222234431232362333322532153332214
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass206 : PLift (vtest6 432053312 256 4096 precision206 = true) := ⟨by decide +kernel⟩
private theorem block206 : Covers 432053312 434150464 :=
  covers_six 432053312 256 4096 precision206 (by decide) (by decide) pass206.down

private def precision207 : ℕ := 0x3223233324222232333227523333323224333244534224323332642632124224432334233242223343243333253323323313233225422322342324323212334333222342351333523342233243334442442534323273263343413453123434233232363223222231234538244222332333323234422132533423442332332443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass207 : PLift (vtest6 434150464 256 4096 precision207 = true) := ⟨by decide +kernel⟩
private theorem block207 : Covers 434150464 436247616 :=
  covers_six 434150464 256 4096 precision207 (by decide) (by decide) pass207.down

private def precision208 : ℕ := 0x4422323221333343533233333232423433235332223345312234423532433244322522235444343423223522323723433248534224232337333223333322443434412322343334252423232434335235333323534333262235333432334353234524222633343325223322343233331412224332622334324243333432232734
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass208 : PLift (vtest6 436247616 256 4096 precision208 = true) := ⟨by decide +kernel⟩
private theorem block208 : Covers 436247616 438344768 :=
  covers_six 436247616 256 4096 precision208 (by decide) (by decide) pass208.down

private def precision209 : ℕ := 0x3233263223245333324333453434432454232422326333433332333464343324268222345223232234322333543422242223324335323523245432343334523433443226343322352323232333312334242533344335232224343352333243333433223223323343435333426444433333523223333233253223233242255423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass209 : PLift (vtest6 438344768 256 4096 precision209 = true) := ⟨by decide +kernel⟩
private theorem block209 : Covers 438344768 440441920 :=
  covers_six 438344768 256 4096 precision209 (by decide) (by decide) pass209.down

private def precision210 : ℕ := 0x423224342332373533232333554235322423314323423335332235253232323414333434232254353333344233453333233232322543434323234232337333332342234223124335332322342432514313323442344343333254324442335224423a324432232343462225132322423233425343522433253622232323524434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass210 : PLift (vtest6 440441920 256 4096 precision210 = true) := ⟨by decide +kernel⟩
private theorem block210 : Covers 440441920 442539072 :=
  covers_six 440441920 256 4096 precision210 (by decide) (by decide) pass210.down

private def precision211 : ℕ := 0x4533234442222322343326322233323223642343344354244223223344422734352423323433333422335352323634232322343332133532533362543133232435213253554234443323254323224233533454342424233424546332223224343542334333326342533222436143343434143324522316362233423333533122
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass211 : PLift (vtest6 442539072 256 4096 precision211 = true) := ⟨by decide +kernel⟩
private theorem block211 : Covers 442539072 444636224 :=
  covers_six 442539072 256 4096 precision211 (by decide) (by decide) pass211.down

private def precision212 : ℕ := 0x2132333223232322433223333662343323422133223331335332346423323222432454332425322324432243545333233534352332323232432342333334336545322322663133432422223322232332334433224534234242343365325244322232223363243332423343334444342344423222223323233242524324232223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass212 : PLift (vtest6 444636224 256 4096 precision212 = true) := ⟨by decide +kernel⟩
private theorem block212 : Covers 444636224 446733376 :=
  covers_six 444636224 256 4096 precision212 (by decide) (by decide) pass212.down

private def precision213 : ℕ := 0x2343543332133433432438632214244244344334153223323323333434234424332524333244324533543453252233432224343123333653422343542322332432463332542444244243342332222432422334323223324334423522334332533234664223324332213622333233332352233333323223433424523344132452
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass213 : PLift (vtest6 446733376 256 4096 precision213 = true) := ⟨by decide +kernel⟩
private theorem block213 : Covers 446733376 448830528 :=
  covers_six 446733376 256 4096 precision213 (by decide) (by decide) pass213.down

private def precision214 : ℕ := 0x2233333252323432322423263344513533322332312224433323242432322432243233323334325242242331232334234222423334222253332523332335324512333343422542134322333223323333335422333234424322334323334452323324233523552232432453256343222334342623343442323343322322344442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass214 : PLift (vtest6 448830528 256 4096 precision214 = true) := ⟨by decide +kernel⟩
private theorem block214 : Covers 448830528 450927680 :=
  covers_six 448830528 256 4096 precision214 (by decide) (by decide) pass214.down

private def precision215 : ℕ := 0x3333423343226233333443423353323443333232323322333353334242322523624522333143364332235334336243233425352342343552433333432352333323244443333332253343333423252443224343243323333321334322522321342323331223323333243342452143223243323333246323513534333236333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass215 : PLift (vtest6 450927680 256 4096 precision215 = true) := ⟨by decide +kernel⟩
private theorem block215 : Covers 450927680 453024832 :=
  covers_six 450927680 256 4096 precision215 (by decide) (by decide) pass215.down

private def precision216 : ℕ := 0x2328322244232224544333242353332323533132223442223344333233232422244423234323452234441431253263124322342424243232334433343333533334434448224422222323432534434324233232322334323334232243423324232333242322323324343533433324524441524342342333263334354342443732
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass216 : PLift (vtest6 453024832 256 4096 precision216 = true) := ⟨by decide +kernel⟩
private theorem block216 : Covers 453024832 455121984 :=
  covers_six 453024832 256 4096 precision216 (by decide) (by decide) pass216.down

private def precision217 : ℕ := 0x2336224322233233322345232333232443522354547225322326424223234323224623244233334513223343333325542222232434323335252232444423244423244423333243223324332325324322233522243554433232322226232322333333522337343534336334223323332345522342334323244346242425443355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass217 : PLift (vtest6 455121984 256 4096 precision217 = true) := ⟨by decide +kernel⟩
private theorem block217 : Covers 455121984 457219136 :=
  covers_six 455121984 256 4096 precision217 (by decide) (by decide) pass217.down

private def precision218 : ℕ := 0x3533443442332333531323222333333343343234324336322343226443225333333234232233543343243323324534443244232344252233332332422322231245634433254324443624334225524333332222522326255434223234222343433444224333346334342324332432232723323413334432323424333224334434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass218 : PLift (vtest6 457219136 256 4096 precision218 = true) := ⟨by decide +kernel⟩
private theorem block218 : Covers 457219136 459316288 :=
  covers_six 457219136 256 4096 precision218 (by decide) (by decide) pass218.down

private def precision219 : ℕ := 0x4432232432425233524333332334442422533342314333234424542533544333344333433252342332455521336533323334226322442324222222331334443343233532522244333335333323322333243333423422333333343143333242133242233243233243224223232543223423424343223394243252623344634242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass219 : PLift (vtest6 459316288 256 4096 precision219 = true) := ⟨by decide +kernel⟩
private theorem block219 : Covers 459316288 461413440 :=
  covers_six 459316288 256 4096 precision219 (by decide) (by decide) pass219.down

private def precision220 : ℕ := 0x3323323333342532333323253433223332643223442443333334334331242543353342325242253441232334232422243323324432345213233342242342433432222553322465343224332334333224333332442352334245342364343243223352324223353732342333333533325234242223334252324254325342224343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass220 : PLift (vtest6 461413440 256 4096 precision220 = true) := ⟨by decide +kernel⟩
private theorem block220 : Covers 461413440 463510592 :=
  covers_six 461413440 256 4096 precision220 (by decide) (by decide) pass220.down

private def precision221 : ℕ := 0x2325422223333322342423335433662323222333243232534234533234232343343344532434332523325563324332222222643424222232323544342213453333454213122422425354232423234213542323357342232334322233332522222233163731323332426454227322343244342335523223353463223332423323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass221 : PLift (vtest6 463510592 256 4096 precision221 = true) := ⟨by decide +kernel⟩
private theorem block221 : Covers 463510592 465607744 :=
  covers_six 463510592 256 4096 precision221 (by decide) (by decide) pass221.down

private def precision222 : ℕ := 0x4334333242432347656423233232342243354223232424324233242334232233433135323334353264422334332352332533244423333134351224232231133233254333433336243413243242432222423336345343442462332333334243223334333342432523534223212233433431212242223233342434334324324553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass222 : PLift (vtest6 465607744 256 4096 precision222 = true) := ⟨by decide +kernel⟩
private theorem block222 : Covers 465607744 467704896 :=
  covers_six 465607744 256 4096 precision222 (by decide) (by decide) pass222.down

private def precision223 : ℕ := 0x4343223533332331244252142233332424323233452334333264332343452232322432322243235434314332332233332431333212333433232227234732333442333543232132337223333224224533233243324324344224437433232231322323433234334322323323334534453242343414343233444223232332332437
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass223 : PLift (vtest6 467704896 256 4096 precision223 = true) := ⟨by decide +kernel⟩
private theorem block223 : Covers 467704896 469802048 :=
  covers_six 467704896 256 4096 precision223 (by decide) (by decide) pass223.down

private def precision224 : ℕ := 0x5432322522253233543324224335323222333353322332342343453233342324423322333233323364333454342435333342243224235332233342223343233233552623632343524475432223524533333153335423313333453422426222463332356424323243232233636323352233532232263224331642323422242223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass224 : PLift (vtest6 469802048 256 4096 precision224 = true) := ⟨by decide +kernel⟩
private theorem block224 : Covers 469802048 471899200 :=
  covers_six 469802048 256 4096 precision224 (by decide) (by decide) pass224.down

private def precision225 : ℕ := 0x2343323324325332223433252233321432143333334426343232322435234213323323324232334332222343322412433324433344325544256232352232424133523234443252332242232233322734333432343323332242535423423224322322233421244324435322264233333233453322332643223373233343223433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass225 : PLift (vtest6 471899200 256 4096 precision225 = true) := ⟨by decide +kernel⟩
private theorem block225 : Covers 471899200 473996352 :=
  covers_six 471899200 256 4096 precision225 (by decide) (by decide) pass225.down

private def precision226 : ℕ := 0x2324441343332332253222272433332224323322433334564263263223233332333232323322145433332222342232233443322233222213525324333232233252323233721323324244333232344724343442352324233445324322622343222212232425324231242234332333335364343632433623442433332224223353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass226 : PLift (vtest6 473996352 256 4096 precision226 = true) := ⟨by decide +kernel⟩
private theorem block226 : Covers 473996352 476093504 :=
  covers_six 473996352 256 4096 precision226 (by decide) (by decide) pass226.down

private def precision227 : ℕ := 0x3244233324332233232644334322334335242325243323432332422341323532422325433234232432244333423244223353235344333222343232525343243332232435444433425323242523232333432332424322413354333243333435232223322352352243332342247222321323332224222434545342323213333322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass227 : PLift (vtest6 476093504 256 4096 precision227 = true) := ⟨by decide +kernel⟩
private theorem block227 : Covers 476093504 478190656 :=
  covers_six 476093504 256 4096 precision227 (by decide) (by decide) pass227.down

private def precision228 : ℕ := 0x3243215336433233323314332222333232433333232434233343434332325333236332324232222222313332242373313632323435245432234232334225332324224233326534432433332234434432331335452423333325242343333423323332234223634425122223332322221342333342343263333232342363332333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass228 : PLift (vtest6 478190656 256 4096 precision228 = true) := ⟨by decide +kernel⟩
private theorem block228 : Covers 478190656 480287808 :=
  covers_six 478190656 256 4096 precision228 (by decide) (by decide) pass228.down

private def precision229 : ℕ := 0x3337334334433332453343337334422422433233333254323733344222423224233264534342535233232354233242333343534433334453335222424434434322434443322332523232553234232233442324133244334334342343222342434233443333432323235522223532332413332432334332332233344343344253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass229 : PLift (vtest6 480287808 256 4096 precision229 = true) := ⟨by decide +kernel⟩
private theorem block229 : Covers 480287808 482384960 :=
  covers_six 480287808 256 4096 precision229 (by decide) (by decide) pass229.down

private def precision230 : ℕ := 0x5333233334232222222332374333333422333343233522333524423213442422452332251244233225352336252242322235333232363343455232222353234343334433424464232422223223323452352343365313342225422423343325442344322232234152224333222324234522523434332423323343425323323522
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass230 : PLift (vtest6 482384960 256 4096 precision230 = true) := ⟨by decide +kernel⟩
private theorem block230 : Covers 482384960 484482112 :=
  covers_six 482384960 256 4096 precision230 (by decide) (by decide) pass230.down

private def precision231 : ℕ := 0x2652333423133145423455333422222242327652423632333362234622334233324243243323223633225333223333624332243223244234323243232234333243432333323234293333243433343333342453323333232336253273442474332424142332243243222222334532343333222534244232432443443435443123
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass231 : PLift (vtest6 484482112 256 4096 precision231 = true) := ⟨by decide +kernel⟩
private theorem block231 : Covers 484482112 486579264 :=
  covers_six 484482112 256 4096 precision231 (by decide) (by decide) pass231.down

private def precision232 : ℕ := 0x3222332623323234323243322335213233523353543443251442334332333423433233244242432242232224543221332142223332223332333234424333433235233323433454245423333233231232232323323222322133524233334233232532223432433324433443335422222352312422424432533254332224332222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass232 : PLift (vtest6 486579264 256 4096 precision232 = true) := ⟨by decide +kernel⟩
private theorem block232 : Covers 486579264 488676416 :=
  covers_six 486579264 256 4096 precision232 (by decide) (by decide) pass232.down

private def precision233 : ℕ := 0x2333343532534223327322333234232321333343422333423234333232533323322234354122133632342523321242353433223632346343413234222432425232133443424442533222233533242344232223252223224333322225323323333423432323221343233423433332522523235363322334124323342234242333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass233 : PLift (vtest6 488676416 256 4096 precision233 = true) := ⟨by decide +kernel⟩
private theorem block233 : Covers 488676416 490773568 :=
  covers_six 488676416 256 4096 precision233 (by decide) (by decide) pass233.down

private def precision234 : ℕ := 0x6264526333322432444322433332333523322331254333223224333233232532335352634342423233323312333422322452552232323443132242434323323336333536223224444224333232346224222333444342232423434442333234532244324343342234254334213333633233333333323383423223633252335342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass234 : PLift (vtest6 490773568 256 4096 precision234 = true) := ⟨by decide +kernel⟩
private theorem block234 : Covers 490773568 492870720 :=
  covers_six 490773568 256 4096 precision234 (by decide) (by decide) pass234.down

private def precision235 : ℕ := 0x3433333242225234345342234333232331362243332443354333232343332323333232321214525243532424224252232342342334234342333332224233333223453422442322435343433222222241222332223223233236355542563223333342326482323263243232342343322332226342333433322232323225322222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass235 : PLift (vtest6 492870720 256 4096 precision235 = true) := ⟨by decide +kernel⟩
private theorem block235 : Covers 492870720 494967872 :=
  covers_six 492870720 256 4096 precision235 (by decide) (by decide) pass235.down

private def precision236 : ℕ := 0x3254343333233325531253435252242234524233423353343423234234422432243234423362542222523233353252344223323222422425535222234523443323442623345324243352344313423322633222433533337332316242224243534234422224423454243422334332323332346237525433433342224322223232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass236 : PLift (vtest6 494967872 256 4096 precision236 = true) := ⟨by decide +kernel⟩
private theorem block236 : Covers 494967872 497065024 :=
  covers_six 494967872 256 4096 precision236 (by decide) (by decide) pass236.down

private def precision237 : ℕ := 0x2324335345322234422433542343343234143532323434334336134233344432333223622372223244322223113333444444323222237323633354332524442243255252333334342343424433323253254324242353322233435224233322334324223351322424323362232324232252324323242144313435215343523322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass237 : PLift (vtest6 497065024 256 4096 precision237 = true) := ⟨by decide +kernel⟩
private theorem block237 : Covers 497065024 499162176 :=
  covers_six 497065024 256 4096 precision237 (by decide) (by decide) pass237.down

private def precision238 : ℕ := 0x3341333423252323322452333234462334232223363352243323345333222322342325342332443331242432343332433243344333343333223334435235233354333264443244334243235544632442333232224133324274243232434543255224432425225322333333424332334327143331624322214622225345345532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass238 : PLift (vtest6 499162176 256 4096 precision238 = true) := ⟨by decide +kernel⟩
private theorem block238 : Covers 499162176 501259328 :=
  covers_six 499162176 256 4096 precision238 (by decide) (by decide) pass238.down

private def precision239 : ℕ := 0x3243452523645322253333233344223435422433352424232332423514313373234332233423523232235325444454733233312424333523223442335423434234464444333332433333332432222222333321334322443224323522423233243343224331333342322243234342233213233323334524233322223432345224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass239 : PLift (vtest6 501259328 256 4096 precision239 = true) := ⟨by decide +kernel⟩
private theorem block239 : Covers 501259328 503356480 :=
  covers_six 501259328 256 4096 precision239 (by decide) (by decide) pass239.down

private def precision240 : ℕ := 0x2213345222446222242232343223233433332233322232145363223622552423333222332224534335353633532342433232823363312232213342224323523333223222522244352533235343132224233234234422352223332222533344332242321332424224332324433344332333523225332252223452433642333422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass240 : PLift (vtest6 503356480 256 4096 precision240 = true) := ⟨by decide +kernel⟩
private theorem block240 : Covers 503356480 505453632 :=
  covers_six 503356480 256 4096 precision240 (by decide) (by decide) pass240.down

private def precision241 : ℕ := 0x3334344362442623312222233433333224345342333432441453334223323222334433533532323444234425244334426334432353433233424533443522242363343244424423224212435233213334326423236322245434334344433343332222334223243743322433233323323223235234443252552225242224364334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass241 : PLift (vtest6 505453632 256 4096 precision241 = true) := ⟨by decide +kernel⟩
private theorem block241 : Covers 505453632 507550784 :=
  covers_six 505453632 256 4096 precision241 (by decide) (by decide) pass241.down

private def precision242 : ℕ := 0x3234313232436322524332254242232332333443242323243333232343454233432434422334234635252332142442253333423412224243323623323333432343344343431233455333334232323224322332333335324223244442222432243443423323432444232224374443434323543233523332533543355344331434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass242 : PLift (vtest6 507550784 256 4096 precision242 = true) := ⟨by decide +kernel⟩
private theorem block242 : Covers 507550784 509647936 :=
  covers_six 507550784 256 4096 precision242 (by decide) (by decide) pass242.down

private def precision243 : ℕ := 0x4452343423542233342442345413322344224223323224433254312232323324333232543434233332234332255534432242232433324334223422122422433338623443323333222323334364235436455523223342333422332433223434322422736631523323327322244334553533633334324423223333262733352333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass243 : PLift (vtest6 509647936 256 4096 precision243 = true) := ⟨by decide +kernel⟩
private theorem block243 : Covers 509647936 511745088 :=
  covers_six 509647936 256 4096 precision243 (by decide) (by decide) pass243.down

private def precision244 : ℕ := 0x2444534342323332223322622335233364333325443322322324323443253234324323824312233343334332253143333533224323432433222322344343222333342342332335332344433322225232335434232442432232332341432525243322233342432322235335334232233242325324323322243523244433252322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass244 : PLift (vtest6 511745088 256 4096 precision244 = true) := ⟨by decide +kernel⟩
private theorem block244 : Covers 511745088 513842240 :=
  covers_six 511745088 256 4096 precision244 (by decide) (by decide) pass244.down

private def precision245 : ℕ := 0x3534333422333522523342423234262433432343332232333224453321524433453324222532622323325322343224336155241432343362342334333332313244234321534233323324433242321223332242326421333333325133524342434234322632332323334333633442233233333232333335332533432324443423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass245 : PLift (vtest6 513842240 256 4096 precision245 = true) := ⟨by decide +kernel⟩
private theorem block245 : Covers 513842240 515939392 :=
  covers_six 513842240 256 4096 precision245 (by decide) (by decide) pass245.down

private def precision246 : ℕ := 0x3433222222412532334533424331441222333413322231423343334232542432334423254242233232263232633332224332223423232332443333425322343343643631334223753624333224344225221233243522333225434223333253334333444136344224432222423432534454243233242242232442342343242253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass246 : PLift (vtest6 515939392 256 4096 precision246 = true) := ⟨by decide +kernel⟩
private theorem block246 : Covers 515939392 518036544 :=
  covers_six 515939392 256 4096 precision246 (by decide) (by decide) pass246.down

private def precision247 : ℕ := 0x1652523143324242223232422352235532323523525344442333332434222333234222124523331222533533345324443373521332253332235333333634333443342512633342325232333222323232334342353243223233333322322443343223233543333254323264226243322342242422433335244344221331322234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass247 : PLift (vtest6 518036544 256 4096 precision247 = true) := ⟨by decide +kernel⟩
private theorem block247 : Covers 518036544 520133696 :=
  covers_six 518036544 256 4096 precision247 (by decide) (by decide) pass247.down

private def precision248 : ℕ := 0x3424424233422342332442433323423332434332523334213543334444444432343343233453332412323234432232232321322233442432631333133453343464335442433333425422322432223245223343534424324332433344425462323323323342432333223332433232522334224533542443236238323434333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass248 : PLift (vtest6 520133696 256 4096 precision248 = true) := ⟨by decide +kernel⟩
private theorem block248 : Covers 520133696 522230848 :=
  covers_six 520133696 256 4096 precision248 (by decide) (by decide) pass248.down

private def precision249 : ℕ := 0x3223222432324335232623333252432223322323235242224322332432233322222333341562232212224332432335625422233234322427233423232232422232331343233333233132355322323232326333233232333432333332432342222344344434262243533213443542242353224534342222456342523342641236
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass249 : PLift (vtest6 522230848 256 4096 precision249 = true) := ⟨by decide +kernel⟩
private theorem block249 : Covers 522230848 524328000 :=
  covers_six 522230848 256 4096 precision249 (by decide) (by decide) pass249.down

private def precision250 : ℕ := 0x5425333542431223553232343334323533233323224222232232244263333434523422225342223244324254346522334423332452422344423235233314423333224445252323333253343332323632334333443223263432326222334323333334342342463322232363433363442524333543433432424443543323433233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass250 : PLift (vtest6 524328000 256 4096 precision250 = true) := ⟨by decide +kernel⟩
private theorem block250 : Covers 524328000 526425152 :=
  covers_six 524328000 256 4096 precision250 (by decide) (by decide) pass250.down

private def precision251 : ℕ := 0x3544343233433322436426335344434324523243332544232333223133434323123333433322232272442422343432322325523543323224233344344434425436423124422323334332316354324634423342243232334533232234444224354324232342223334423323333653235423334422243323343342241632422333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass251 : PLift (vtest6 526425152 256 4096 precision251 = true) := ⟨by decide +kernel⟩
private theorem block251 : Covers 526425152 528522304 :=
  covers_six 526425152 256 4096 precision251 (by decide) (by decide) pass251.down

private def precision252 : ℕ := 0x2343343442223234232334343455232323355222335435232332333242323443114221343333433335331253323332522233253313232353344442413341433233433423634224343123653223333327243446523224363323315132424243433323224413333322233234434422223322322633344223345336332343224345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass252 : PLift (vtest6 528522304 256 4096 precision252 = true) := ⟨by decide +kernel⟩
private theorem block252 : Covers 528522304 530619456 :=
  covers_six 528522304 256 4096 precision252 (by decide) (by decide) pass252.down

private def precision253 : ℕ := 0x4323243324363122334222542432435224342323353222344346222333242223253333222224233414353223433234333123133232532243222433423233222242452544333742322542332132224342243333322223233323234432433344333224324343544232332534242332534223213422525245322224445323243643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass253 : PLift (vtest6 530619456 256 4096 precision253 = true) := ⟨by decide +kernel⟩
private theorem block253 : Covers 530619456 532716608 :=
  covers_six 530619456 256 4096 precision253 (by decide) (by decide) pass253.down

private def precision254 : ℕ := 0x2344275233533336333423443532333242433235244536323333334342322236334332263344323422534413423313332324423242453233333222234432333324435434237443224222222233433233422553422422252212333233313424233524233226343253234362332232243263632223313233422334422452252233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass254 : PLift (vtest6 532716608 256 4096 precision254 = true) := ⟨by decide +kernel⟩
private theorem block254 : Covers 532716608 534813760 :=
  covers_six 532716608 256 4096 precision254 (by decide) (by decide) pass254.down

private def precision255 : ℕ := 0x3325334244435343432434334335657323332532221332213523323543236333243514232722272342224424252332472223232326324233243442233331322653342425242324332353343332233436344323223646422333233334234564324334332313223233332232434322424242324343422334332342223443332624
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass255 : PLift (vtest6 534813760 256 4096 precision255 = true) := ⟨by decide +kernel⟩
private theorem block255 : Covers 534813760 536910912 :=
  covers_six 534813760 256 4096 precision255 (by decide) (by decide) pass255.down

private def precision256 : ℕ := 0x3523425243423234232373343243323436423322323342364241433233323322325453422333222332212244253226222333343334335224423333253333443342224333243543332232332322336243533333333333342334312342334233332233334354562432223323452443433343232242453336222354533323344332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass256 : PLift (vtest6 536910912 256 4096 precision256 = true) := ⟨by decide +kernel⟩
private theorem block256 : Covers 536910912 539008064 :=
  covers_six 536910912 256 4096 precision256 (by decide) (by decide) pass256.down

private def precision257 : ℕ := 0x3333424232543335235133335243223425232442335332432322474323423333222433333244433222534133324342332547622322336434314223232643332424334243343323134322233233223222354331332343333432323342533435243233324314334534324225432334333334332543422233422253434342324464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass257 : PLift (vtest6 539008064 256 4096 precision257 = true) := ⟨by decide +kernel⟩
private theorem block257 : Covers 539008064 541105216 :=
  covers_six 539008064 256 4096 precision257 (by decide) (by decide) pass257.down

private def precision258 : ℕ := 0x1332433422334324334433333332324122232334341433444522232454432332322332222432233342343253352223232223333434343262333333355332432352335354332344223333223435243232322323332333226233333432433322233232332442335233342323123322423124323424323232443322343332553322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass258 : PLift (vtest6 541105216 256 4096 precision258 = true) := ⟨by decide +kernel⟩
private theorem block258 : Covers 541105216 543202368 :=
  covers_six 541105216 256 4096 precision258 (by decide) (by decide) pass258.down

private def precision259 : ℕ := 0x2542423344333355832232234342322343332223336222334224262322221344332234633342322232534333533235363345253322342432334323232232224343323143232442333245444524342543225224333343241343342322333271324323222324344243333232522323365563334444233433533433323321233234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass259 : PLift (vtest6 543202368 256 4096 precision259 = true) := ⟨by decide +kernel⟩
private theorem block259 : Covers 543202368 545299520 :=
  covers_six 543202368 256 4096 precision259 (by decide) (by decide) pass259.down

private def precision260 : ℕ := 0x22332334335533333333345254324252222342323623322522226234332354333432433226333323222352338333333232342233533334232323333434434533332322432235222233933433243434244622242323222334324343323542333462222336353441233233323442443332224333463434a6342243132123353544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass260 : PLift (vtest6 545299520 256 4096 precision260 = true) := ⟨by decide +kernel⟩
private theorem block260 : Covers 545299520 547396672 :=
  covers_six 545299520 256 4096 precision260 (by decide) (by decide) pass260.down

private def precision261 : ℕ := 0x3232232523333235433243232242322322334223231256432533333433323343563343323422433355533243323355222323354333422424424442422323642445352253312233244323432314224542323223333423423323333343423344332433333433322532223534222223442231324432435233333453444222324243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass261 : PLift (vtest6 547396672 256 4096 precision261 = true) := ⟨by decide +kernel⟩
private theorem block261 : Covers 547396672 549493824 :=
  covers_six 547396672 256 4096 precision261 (by decide) (by decide) pass261.down

private def precision262 : ℕ := 0x1332442453336533222322323223344433333253333233324433333332224433423345233633243334323343224322343563263433233333332432233223322343233222553253342642276222254443333323334333433422323223143433232244342412333243222343223344242243324232254222232323223324233325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass262 : PLift (vtest6 549493824 256 4096 precision262 = true) := ⟨by decide +kernel⟩
private theorem block262 : Covers 549493824 551590976 :=
  covers_six 549493824 256 4096 precision262 (by decide) (by decide) pass262.down

private def precision263 : ℕ := 0x3442352422223323222363224324513433632363244232533333356233321423332324225224332242336353533233213336343224255333323333522332422433526233324222333543332333222353632332443342323343433232233222234125332433323822332222342232332342332323223652324232533244333353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass263 : PLift (vtest6 551590976 256 4096 precision263 = true) := ⟨by decide +kernel⟩
private theorem block263 : Covers 551590976 553688128 :=
  covers_six 551590976 256 4096 precision263 (by decide) (by decide) pass263.down

private def precision264 : ℕ := 0x3323212442332242344323335233242323324333323233335133343342243243233223223333324223342223324538622324234223342223344232333423222323233434446452432333353354394222432344422353322232433223223242532423423232242332232243523224223243334532532445313433224522523322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass264 : PLift (vtest6 553688128 256 4096 precision264 = true) := ⟨by decide +kernel⟩
private theorem block264 : Covers 553688128 555785280 :=
  covers_six 553688128 256 4096 precision264 (by decide) (by decide) pass264.down

private def precision265 : ℕ := 0x3423524223333242232224323342342334153544343362423263532156332234423353432333233332433324363443332632235344333323322344272352324423323332324334334323534333222434233333222233274344432222333328323333344424323423425355432242322231223255323322342444432323324343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass265 : PLift (vtest6 555785280 256 4096 precision265 = true) := ⟨by decide +kernel⟩
private theorem block265 : Covers 555785280 557882432 :=
  covers_six 555785280 256 4096 precision265 (by decide) (by decide) pass265.down

private def precision266 : ℕ := 0x3363335252442432352224322233533232233233334222344234333432532422243323344343543242424333332533222323223436333233343235442421342234542323533332252243322533432232244353432332333614232332324234232455242332435334262425236533243252232512322534454452342423442423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass266 : PLift (vtest6 557882432 256 4096 precision266 = true) := ⟨by decide +kernel⟩
private theorem block266 : Covers 557882432 559979584 :=
  covers_six 557882432 256 4096 precision266 (by decide) (by decide) pass266.down

private def precision267 : ℕ := 0x3733223123323432232222232253232532353322322523223323424243344534334314343344242432332333352243443453333343334452324344223246362333323222532333343234324363364223124434361224422332322454234422332337533332222343344422223324223233243343334353442322562352223322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass267 : PLift (vtest6 559979584 256 4096 precision267 = true) := ⟨by decide +kernel⟩
private theorem block267 : Covers 559979584 562076736 :=
  covers_six 559979584 256 4096 precision267 (by decide) (by decide) pass267.down

private def precision268 : ℕ := 0x2332423232255344332523334322332332223353123324223234222432423423233241325333333732422223342433341234222235343232322534334332322344735333232343334233332353322223423333332345223233421533232233452343245425325442333232323434432233342243442323623322223422424335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass268 : PLift (vtest6 562076736 256 4096 precision268 = true) := ⟨by decide +kernel⟩
private theorem block268 : Covers 562076736 564173888 :=
  covers_six 562076736 256 4096 precision268 (by decide) (by decide) pass268.down

private def precision269 : ℕ := 0x3223223333333433324423443244134322253326326334341352353233734342322323552333323324423232333345233223334344412335231225346623336222443326233422332334325325333353417623423333443234333334322223243322432233342433221334372234234244232343362543424233232223443353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass269 : PLift (vtest6 564173888 256 4096 precision269 = true) := ⟨by decide +kernel⟩
private theorem block269 : Covers 564173888 566271040 :=
  covers_six 564173888 256 4096 precision269 (by decide) (by decide) pass269.down

private def precision270 : ℕ := 0x1254242332342233433533522343322532423233312432322322522124244422232433424442324534535332223332323245423233232234322323224434333222354343342332333542333443342251223325323333424232543232232322346342243332333232333232332432323423225383322233233433324233322233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass270 : PLift (vtest6 566271040 256 4096 precision270 = true) := ⟨by decide +kernel⟩
private theorem block270 : Covers 566271040 568368192 :=
  covers_six 566271040 256 4096 precision270 (by decide) (by decide) pass270.down

private def precision271 : ℕ := 0x2323322444232223233333333323453326134233223223334333232553545252222224233433432233344332243334333222333363323423434123332223444223254324232352333446833332333222435332245332323323365222333235333333434234334443333424325331223522434343333432334235243243432332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass271 : PLift (vtest6 568368192 256 4096 precision271 = true) := ⟨by decide +kernel⟩
private theorem block271 : Covers 568368192 570465344 :=
  covers_six 568368192 256 4096 precision271 (by decide) (by decide) pass271.down

private def precision272 : ℕ := 0x2333242333252234222333433343433433346423237234323443333334233322343233433543323323324533342222333223322243332244543247213423443333232433222222233332223343334233232234423342324322222232247524323342243442332226522343543324232343434422423545434732533343223233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass272 : PLift (vtest6 570465344 256 4096 precision272 = true) := ⟨by decide +kernel⟩
private theorem block272 : Covers 570465344 572562496 :=
  covers_six 570465344 256 4096 precision272 (by decide) (by decide) pass272.down

private def precision273 : ℕ := 0x2432233232224333323224424333333323323334533224453534334222362323331224352224434333333325223332233343333423422232234424444434222223334532243333433232332233222316423224324443533322233225232335232224222433333224233234414344432445234344323334323343232347542244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass273 : PLift (vtest6 572562496 256 4096 precision273 = true) := ⟨by decide +kernel⟩
private theorem block273 : Covers 572562496 574659648 :=
  covers_six 572562496 256 4096 precision273 (by decide) (by decide) pass273.down

private def precision274 : ℕ := 0x2253222523243236243343333223333333222324235332244343135323423322534323443334333513223322322332323353432425242222333233134344333243345323343243522243345423233343422253333432243342432342351323254223222423222333134434333344332243321232422233332233433225233435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass274 : PLift (vtest6 574659648 256 4096 precision274 = true) := ⟨by decide +kernel⟩
private theorem block274 : Covers 574659648 576756800 :=
  covers_six 574659648 256 4096 precision274 (by decide) (by decide) pass274.down

private def precision275 : ℕ := 0x3233222333232325333322344343222333222243223374434332333322332344324333343332233353423342453332233322222453443223222333245332334243442245335325232226623233543332233532222325444343236232253344423333344444232324432324322654114234323544222283414524454332233133
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass275 : PLift (vtest6 576756800 256 4096 precision275 = true) := ⟨by decide +kernel⟩
private theorem block275 : Covers 576756800 578853952 :=
  covers_six 576756800 256 4096 precision275 (by decide) (by decide) pass275.down

private def precision276 : ℕ := 0x3432324324334333355553233223334323232444234344344543243341343526232243323522332332223333333125432345534335433423223433432433223542332433243423423333243321424331334434335663424432242223243224344323222422232232634123244432343342322423342623333432234224223212
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass276 : PLift (vtest6 578853952 256 4096 precision276 = true) := ⟨by decide +kernel⟩
private theorem block276 : Covers 578853952 580951104 :=
  covers_six 578853952 256 4096 precision276 (by decide) (by decide) pass276.down

private def precision277 : ℕ := 0x3331432433322224344323343322342336214433324523332724335233353134234352242323333322222333233442343343233533348223322133442325543342243433533332332445534333646443225233324323233223444334223472241422435433232333232333423327233733442342233243334324423332543333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass277 : PLift (vtest6 580951104 256 4096 precision277 = true) := ⟨by decide +kernel⟩
private theorem block277 : Covers 580951104 583048256 :=
  covers_six 580951104 256 4096 precision277 (by decide) (by decide) pass277.down

private def precision278 : ℕ := 0x4333432333342233242354233324337315322323244235225232333433242645223722544723535232343243342222323334331223344332343552632542312224242244333223523333432233342232522323355432423631232523234323231332342332532142342423423344433222233312334335356223233422442332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass278 : PLift (vtest6 583048256 256 4096 precision278 = true) := ⟨by decide +kernel⟩
private theorem block278 : Covers 583048256 585145408 :=
  covers_six 583048256 256 4096 precision278 (by decide) (by decide) pass278.down

private def precision279 : ℕ := 0x2434322232333242432335223342235232232253232434442423325323324322235333522232344324231424425333222654344222333322564343333335344433325354335233353423433423334223323327423422324343242423533332333322323235232235232242422332542252333244222422332342222223333244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass279 : PLift (vtest6 585145408 256 4096 precision279 = true) := ⟨by decide +kernel⟩
private theorem block279 : Covers 585145408 587242560 :=
  covers_six 585145408 256 4096 precision279 (by decide) (by decide) pass279.down

private def precision280 : ℕ := 0x3324345343223343333325463222422433434421744732243223343434232424232222343252322a12643242312422334222242332233443232343323324323334343445332222235232234442732324233262536343423244322323424333232333342453232344223532232333233323435262353323322222423332333441
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass280 : PLift (vtest6 587242560 256 4096 precision280 = true) := ⟨by decide +kernel⟩
private theorem block280 : Covers 587242560 589339712 :=
  covers_six 587242560 256 4096 precision280 (by decide) (by decide) pass280.down

private def precision281 : ℕ := 0x3332438224223322333335343233443133233241224222253223223232225224326332221434423242233333113324444332232332423333233633243424323222523333243322214522253252232624324343536212333313433253242343454323443333523453442322262233333222425224342233352312224222522336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass281 : PLift (vtest6 589339712 256 4096 precision281 = true) := ⟨by decide +kernel⟩
private theorem block281 : Covers 589339712 591436864 :=
  covers_six 589339712 256 4096 precision281 (by decide) (by decide) pass281.down

private def precision282 : ℕ := 0x2343322346323244321332323232342684233323244224332222436343324244344322333433532243322324222523564353313473343445234533325233432322624224433332227422322332334323233424332343362324533354322366435233213328322242324424333423323343233332333333442323422333333133
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass282 : PLift (vtest6 591436864 256 4096 precision282 = true) := ⟨by decide +kernel⟩
private theorem block282 : Covers 591436864 593534016 :=
  covers_six 591436864 256 4096 precision282 (by decide) (by decide) pass282.down

private def precision283 : ℕ := 0x3242334325523253343334252323322334333343224223243343362354243443343343435732334243234443533224423434225333235333252432233253533334422222664233364423551433332442222332322322232334221233632323433344342425223452321333234232332423223133422333226453423223332341
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass283 : PLift (vtest6 593534016 256 4096 precision283 = true) := ⟨by decide +kernel⟩
private theorem block283 : Covers 593534016 595631168 :=
  covers_six 593534016 256 4096 precision283 (by decide) (by decide) pass283.down

private def precision284 : ℕ := 0x3223632344322443424422254221214243522342332233312335322334333332423343343235334324344232433223443436242333146434435332534443243523425433323223423324322223334335233243332433335344233734232543444313433264424334334443233434423343334723232233423532222333323433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass284 : PLift (vtest6 595631168 256 4096 precision284 = true) := ⟨by decide +kernel⟩
private theorem block284 : Covers 595631168 597728320 :=
  covers_six 595631168 256 4096 precision284 (by decide) (by decide) pass284.down

private def precision285 : ℕ := 0x3343243332423323434222433533232444424434233233544435233392122233414324323544344333253534244233225232244223643342233453343242433232332333533223323244334332332322335323224425254433243423624432223332423253243234533342432332322633232534333372222433234352334322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass285 : PLift (vtest6 597728320 256 4096 precision285 = true) := ⟨by decide +kernel⟩
private theorem block285 : Covers 597728320 599825472 :=
  covers_six 597728320 256 4096 precision285 (by decide) (by decide) pass285.down

private def precision286 : ℕ := 0x25424342553414324223444343233232323333343232543452331333315432244453333243253224463454433533132433433324432432432343334435434333333542322a3344253334332144472343224423224222325533533313244224373323233442252333322234524332232322532214343324333544442332622323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass286 : PLift (vtest6 599825472 256 4096 precision286 = true) := ⟨by decide +kernel⟩
private theorem block286 : Covers 599825472 601922624 :=
  covers_six 599825472 256 4096 precision286 (by decide) (by decide) pass286.down

private def precision287 : ℕ := 0x2454343335232342343344332334343332323342252233335532334263422332343233522243243333323332653233333222433225424222424333232343433442323224322523222342333423331323234322336222233132343232232513432332222223332232344252222352323222553342224234334223215343363232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass287 : PLift (vtest6 601922624 256 4096 precision287 = true) := ⟨by decide +kernel⟩
private theorem block287 : Covers 601922624 604019776 :=
  covers_six 601922624 256 4096 precision287 (by decide) (by decide) pass287.down

private def precision288 : ℕ := 0x3323334223233343122732343342333332246242233244332452332424232233333322324264226224243332221243323232334433233222232321222232234134243243453524343453244266334333422233323422433433332333223443434244222342344542433232424432322433544342233335333244325433342234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass288 : PLift (vtest6 604019776 256 4096 precision288 = true) := ⟨by decide +kernel⟩
private theorem block288 : Covers 604019776 606116928 :=
  covers_six 604019776 256 4096 precision288 (by decide) (by decide) pass288.down

private def precision289 : ℕ := 0x2444352332534435222432323352244432333232343523252453323443422332344424223333252241433425322424213323222334334233436242432233544332232342633234323334234323333433235233333232332333324533233232342323312235436332422332333333322334332332534425433423354474234222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass289 : PLift (vtest6 606116928 256 4096 precision289 = true) := ⟨by decide +kernel⟩
private theorem block289 : Covers 606116928 608214080 :=
  covers_six 606116928 256 4096 precision289 (by decide) (by decide) pass289.down

private def precision290 : ℕ := 0x2323354353522322333322243531433432563421432332322333335232322222224332322224355322333232323332446334244433243324223343324643333222332335332433323333322442323442445372236233234324434225643333323454334422653243323322343323434344312442354242433323233422424354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass290 : PLift (vtest6 608214080 256 4096 precision290 = true) := ⟨by decide +kernel⟩
private theorem block290 : Covers 608214080 610311232 :=
  covers_six 608214080 256 4096 precision290 (by decide) (by decide) pass290.down

private def precision291 : ℕ := 0x3333232324434443435323333332425343213252424432243562342425343223433232224463643322342432452125433454324223343244242344333332334124333422233533354323242534222434224323353423333236332243222333244222424434333434443442234326353224254223333222242622223323553234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass291 : PLift (vtest6 610311232 256 4096 precision291 = true) := ⟨by decide +kernel⟩
private theorem block291 : Covers 610311232 612408384 :=
  covers_six 610311232 256 4096 precision291 (by decide) (by decide) pass291.down

private def precision292 : ℕ := 0x3232444244342232335432322243232334432443243233324345332324482232354244423425542222323422332334433442344632433233541342226344333453334443324233233333352256423442343452252323332323332433323432333432242524245335342333324323242423253452614422433433233523422524
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass292 : PLift (vtest6 612408384 256 4096 precision292 = true) := ⟨by decide +kernel⟩
private theorem block292 : Covers 612408384 614505536 :=
  covers_six 612408384 256 4096 precision292 (by decide) (by decide) pass292.down

private def precision293 : ℕ := 0x2123323224422333222432334224423432332522422343533333421332325424324342423233353224323323342432242232433333333423342222223223324342234542233633343233223332332445442542343222344334353343523225323233242323222242323333323452364362122242522324343342324235533232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass293 : PLift (vtest6 614505536 256 4096 precision293 = true) := ⟨by decide +kernel⟩
private theorem block293 : Covers 614505536 616602688 :=
  covers_six 614505536 256 4096 precision293 (by decide) (by decide) pass293.down

private def precision294 : ℕ := 0x3324333234332423332232232621245233252224223445324333313333522443232322344232223263223422134433423323242432334323232326542322432244243223444435342344343434342324644222412333435322223323534433343445633333132343235224525242232363232422334232333333535323422323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass294 : PLift (vtest6 616602688 256 4096 precision294 = true) := ⟨by decide +kernel⟩
private theorem block294 : Covers 616602688 618699840 :=
  covers_six 616602688 256 4096 precision294 (by decide) (by decide) pass294.down

private def precision295 : ℕ := 0x3624324531322333232223352243223234213324234635243323324432722333644353532255532343343322434252223233333422222534342344332535333224355345333232335153344335435313523351233442223233323232583222323124332423333222323324233433224333332252263323343432342222432442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass295 : PLift (vtest6 618699840 256 4096 precision295 = true) := ⟨by decide +kernel⟩
private theorem block295 : Covers 618699840 620796992 :=
  covers_six 618699840 256 4096 precision295 (by decide) (by decide) pass295.down

private def precision296 : ℕ := 0x3322323443524334233224343333322223342444332532353243331245422332522333322323322332332221352322333233534334332432332253333242332445525236351534632223453522425533322344234332244333332434225432222414624332322255343432334424332243243333143531333334321332423333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass296 : PLift (vtest6 620796992 256 4096 precision296 = true) := ⟨by decide +kernel⟩
private theorem block296 : Covers 620796992 622894144 :=
  covers_six 620796992 256 4096 precision296 (by decide) (by decide) pass296.down

private def precision297 : ℕ := 0x2223254233423533323465323412232232323537622232353222357233335246435334252333443634534434523623233225332122232444243444243333323244433443323534243342533223232235333351344423234433232324232332342232533253323333444454132255322333233333233332342344235285324243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass297 : PLift (vtest6 622894144 256 4096 precision297 = true) := ⟨by decide +kernel⟩
private theorem block297 : Covers 622894144 624991296 :=
  covers_six 622894144 256 4096 precision297 (by decide) (by decide) pass297.down

private def precision298 : ℕ := 0x2322423233243232222322223443334652323432223423343354234332235323233222322322425324332332412333333322133322522353322322356233343334233432322232332344232323244323242232224432433313334344224344224243224633234233334342342334332424422232334422323223234342243542
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass298 : PLift (vtest6 624991296 256 4096 precision298 = true) := ⟨by decide +kernel⟩
private theorem block298 : Covers 624991296 627088448 :=
  covers_six 624991296 256 4096 precision298 (by decide) (by decide) pass298.down

private def precision299 : ℕ := 0x3334224423433432234223323234244423233343341432324334643342343536332243544534333334534233343223223323343324223423333333233232353341322432323344314335423232222223243323323433535422244232323252233432523324244323523333516446333332533353313353433323333222433432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass299 : PLift (vtest6 627088448 256 4096 precision299 = true) := ⟨by decide +kernel⟩
private theorem block299 : Covers 627088448 629185600 :=
  covers_six 627088448 256 4096 precision299 (by decide) (by decide) pass299.down

private def precision300 : ℕ := 0x3433232434231233322342323422143423162432432232232334343241434223323242233523323334221524545332343422633342434324335223332323433624242331223332313223223322524333332332523242453424334344333233243224533226333334442322274333323232343442232222223222433234333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass300 : PLift (vtest6 629185600 256 4096 precision300 = true) := ⟨by decide +kernel⟩
private theorem block300 : Covers 629185600 631282752 :=
  covers_six 629185600 256 4096 precision300 (by decide) (by decide) pass300.down

private def precision301 : ℕ := 0x3232324244223434443444233324332435252323134343333432422372432333332322533234333434213234433326323444433222324222343433453445324433224332324254224434353332422324242233443342322322222423233334254524343342624322326242334425242442232322333352333426242564333432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass301 : PLift (vtest6 631282752 256 4096 precision301 = true) := ⟨by decide +kernel⟩
private theorem block301 : Covers 631282752 633379904 :=
  covers_six 631282752 256 4096 precision301 (by decide) (by decide) pass301.down

private def precision302 : ℕ := 0x4243333323342333233332244523323331322244234333334232232332232223246334324344243233334232233222223324332433264423335333536234343132235134322122326342323423333232433333233225333333432233222323333424133423447554223424236214132324332254342224461332263225223433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass302 : PLift (vtest6 633379904 256 4096 precision302 = true) := ⟨by decide +kernel⟩
private theorem block302 : Covers 633379904 635477056 :=
  covers_six 633379904 256 4096 precision302 (by decide) (by decide) pass302.down

private def precision303 : ℕ := 0x436332222433334232323333232343324322232232435233224244423432323434234233242332223232335223333424332642243354432223222234233123232433323223243533342253323233225342333333243343442222422452323743233342444343432323533332343332142223232332332c343123334253223343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass303 : PLift (vtest6 635477056 256 4096 precision303 = true) := ⟨by decide +kernel⟩
private theorem block303 : Covers 635477056 637574208 :=
  covers_six 635477056 256 4096 precision303 (by decide) (by decide) pass303.down

private def precision304 : ℕ := 0x3545323244333333345324422426443222334543364343534352424322444323336332336356424224324332352232342423342343353433333534322324523333323246343534334345342333342244333432232423423333332222323334212344333424443322323424222332321232222532442335233632342222143323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass304 : PLift (vtest6 637574208 256 4096 precision304 = true) := ⟨by decide +kernel⟩
private theorem block304 : Covers 637574208 639671360 :=
  covers_six 637574208 256 4096 precision304 (by decide) (by decide) pass304.down

private def precision305 : ℕ := 0x5622233533442323343345223333232333335133424352233222323235234232345323546333333146233232325334434352333254324224423224453333322324422232243234233532223432434443343222445323224325334322633243223234232234332223352423335333333432247331432513254542232422232432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass305 : PLift (vtest6 639671360 256 4096 precision305 = true) := ⟨by decide +kernel⟩
private theorem block305 : Covers 639671360 641768512 :=
  covers_six 639671360 256 4096 precision305 (by decide) (by decide) pass305.down

private def precision306 : ℕ := 0x3344232232233223332242233223323323235343322422234322332224544223233323231352333322542233424334533425434233242432243433333234224333244133233333433143224213433243443324434433435234332242342232338233432247424233134433334434335443232552322242433323243343313345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass306 : PLift (vtest6 641768512 256 4096 precision306 = true) := ⟨by decide +kernel⟩
private theorem block306 : Covers 641768512 643865664 :=
  covers_six 641768512 256 4096 precision306 (by decide) (by decide) pass306.down

private def precision307 : ℕ := 0x2323224333134332351264327352353443234344644424343443434335323234225232333312322233323332333324933342534353443233222252223332342422224322223432242353355223332233231336432335223342323344222334224534233434353425443223233232233232423253222334434332332332224233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass307 : PLift (vtest6 643865664 256 4096 precision307 = true) := ⟨by decide +kernel⟩
private theorem block307 : Covers 643865664 645962816 :=
  covers_six 643865664 256 4096 precision307 (by decide) (by decide) pass307.down

private def precision308 : ℕ := 0x5233345333535423243336423224232351234424443533333334433353323333322333332433324333222533222332234532233253343353233325433342332235232232223535522324223534232332324323423724333328453324334344314253323336333471322423324423343322432333343234434323322243234323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass308 : PLift (vtest6 645962816 256 4096 precision308 = true) := ⟨by decide +kernel⟩
private theorem block308 : Covers 645962816 648059968 :=
  covers_six 645962816 256 4096 precision308 (by decide) (by decide) pass308.down

private def precision309 : ℕ := 0x2423233233423433622324422333325324222232434253224353335322644322233433334434244346212445432244422453336332332332453243455232232443223342243324323356423242433124322543434254752433323334523324322223424533324223223222232432222143432333253342233322332525233532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass309 : PLift (vtest6 648059968 256 4096 precision309 = true) := ⟨by decide +kernel⟩
private theorem block309 : Covers 648059968 650157120 :=
  covers_six 648059968 256 4096 precision309 (by decide) (by decide) pass309.down

private def precision310 : ℕ := 0x2232323722243324323343363351214723423424334323333123341432333222342333232232342443325434323232342333242324223352322343332223324222331133424434344342232342335343242232342382333224332332226313243464132544446423332434344443333622433432332223525424331334343224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass310 : PLift (vtest6 650157120 256 4096 precision310 = true) := ⟨by decide +kernel⟩
private theorem block310 : Covers 650157120 652254272 :=
  covers_six 650157120 256 4096 precision310 (by decide) (by decide) pass310.down

private def precision311 : ℕ := 0x323a245224322343225242335353321333343343234332242322332332322423532232323523333333424141223332232332234656243424353525324322325234133442422234323453333323622423323522232472533233434243343423423463332233333333633542321333242382242422234333332222242222335333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass311 : PLift (vtest6 652254272 256 4096 precision311 = true) := ⟨by decide +kernel⟩
private theorem block311 : Covers 652254272 654351424 :=
  covers_six 652254272 256 4096 precision311 (by decide) (by decide) pass311.down

private def precision312 : ℕ := 0x2424433333222432232443442322233323333532342332222422255343323433523312223383212332334352633335326233522432544334342322543432243332144324522323435252433432232532422232422233332233423533233354322353624523233433322232224424332342322532245333533223433224524332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass312 : PLift (vtest6 654351424 256 4096 precision312 = true) := ⟨by decide +kernel⟩
private theorem block312 : Covers 654351424 656448576 :=
  covers_six 654351424 256 4096 precision312 (by decide) (by decide) pass312.down

private def precision313 : ℕ := 0x2424123322633233334514338234224222342243342312432244633232334232443416323125423333333362333233444232364232325346333332343332223323223522534253544523323334233423422233325533333322432423142423333135222324232442432443422423345324522133234234423223553232433324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass313 : PLift (vtest6 656448576 256 4096 precision313 = true) := ⟨by decide +kernel⟩
private theorem block313 : Covers 656448576 658545728 :=
  covers_six 656448576 256 4096 precision313 (by decide) (by decide) pass313.down

private def precision314 : ℕ := 0x3224324633351333243533342332334352234534723424316452232224133334223354233423322332333323223363233343437332133435524312823527353334243342223326433343423442222222263223322432325333333325323324332325434222334232636334232223342234435434534334132533242434374624
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass314 : PLift (vtest6 658545728 256 4096 precision314 = true) := ⟨by decide +kernel⟩
private theorem block314 : Covers 658545728 660642880 :=
  covers_six 658545728 256 4096 precision314 (by decide) (by decide) pass314.down

private def precision315 : ℕ := 0x3333422423342323234423233232234343223444443322336725322363423233332542333222433235422142523325653423533453322223246233322523523433343333224232332322622324723333324334333432126234344324433322422243243322643324223441433354233223331232234234334324244223482323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass315 : PLift (vtest6 660642880 256 4096 precision315 = true) := ⟨by decide +kernel⟩
private theorem block315 : Covers 660642880 662740032 :=
  covers_six 660642880 256 4096 precision315 (by decide) (by decide) pass315.down

private def precision316 : ℕ := 0x3332353225532343234323333323443223234331314224322332443223623443222323243232553333353335345322323342333323433422232543333362332432322333425432233335434233323234322454234233323346434432322334244223434232454233422322343333224233252332243232332443337322133253
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass316 : PLift (vtest6 662740032 256 4096 precision316 = true) := ⟨by decide +kernel⟩
private theorem block316 : Covers 662740032 664837184 :=
  covers_six 662740032 256 4096 precision316 (by decide) (by decide) pass316.down

private def precision317 : ℕ := 0x3333327342343243342343224222333333352235433323222464342343235442334444334243243242345221332324233512331332232433334232242342434325233321532222333555244253573222322323342333332242336424243342622323332233432332143224322633233223433253222232432424253425332243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass317 : PLift (vtest6 664837184 256 4096 precision317 = true) := ⟨by decide +kernel⟩
private theorem block317 : Covers 664837184 666934336 :=
  covers_six 664837184 256 4096 precision317 (by decide) (by decide) pass317.down

private def precision318 : ℕ := 0x5431243233332234235323353213235142333222332333323528243333333435232321423243423233223433344332234422244334322233332232424223333414444343233632233233432226442235243233253332332313332233433442342234435324472473334423312333411433433242342322342225332233322423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass318 : PLift (vtest6 666934336 256 4096 precision318 = true) := ⟨by decide +kernel⟩
private theorem block318 : Covers 666934336 669031488 :=
  covers_six 666934336 256 4096 precision318 (by decide) (by decide) pass318.down

private def precision319 : ℕ := 0x4533212244422223344245443335363243323244244244333323333332442212233452234432322222322533233423334333245335233233333256421464211423432222532221333333363424723314232343432263334333534134334333532423224433224344223422442233223323324244342332222244325433233332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass319 : PLift (vtest6 669031488 256 4096 precision319 = true) := ⟨by decide +kernel⟩
private theorem block319 : Covers 669031488 671128640 :=
  covers_six 669031488 256 4096 precision319 (by decide) (by decide) pass319.down

private def precision320 : ℕ := 0x2233133233384342433233223333732343554233533324313233522322233334233323543223344633333362323434122342323334332533433244232433542322321152332463423523447423435332332252324632422243232541343233433332345333333222224433133244234323323433234322243431342425333533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass320 : PLift (vtest6 671128640 256 4096 precision320 = true) := ⟨by decide +kernel⟩
private theorem block320 : Covers 671128640 673225792 :=
  covers_six 671128640 256 4096 precision320 (by decide) (by decide) pass320.down

private def precision321 : ℕ := 0x3552232324224433322263526222223523523345343324633252224224333325322332433325223532333343336223322232232342335363233344332223422234535425332523532641245233423223423423233222243443323334533434223322213333433244234252242232532224272423344335434243233343334225
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass321 : PLift (vtest6 673225792 256 4096 precision321 = true) := ⟨by decide +kernel⟩
private theorem block321 : Covers 673225792 675322944 :=
  covers_six 673225792 256 4096 precision321 (by decide) (by decide) pass321.down

private def precision322 : ℕ := 0x2236234334343235323233662352132324323352332353441222223223245533533234234572433543252223373464222531235443523334352453432222544335332332422335542243424454442381423342337343232213243333322322533434357333333333224422424514352223344433335334222335424233233423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass322 : PLift (vtest6 675322944 256 4096 precision322 = true) := ⟨by decide +kernel⟩
private theorem block322 : Covers 675322944 677420096 :=
  covers_six 675322944 256 4096 precision322 (by decide) (by decide) pass322.down

private def precision323 : ℕ := 0x2333224324432433223322234233343324243122323422233534323322325333333222331332333363423233334132342433222323433424332233233255222233243421442352232334432353323322323333322122222442634324433325346333422243323336323323234364433353235334333342332233343424433545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass323 : PLift (vtest6 677420096 256 4096 precision323 = true) := ⟨by decide +kernel⟩
private theorem block323 : Covers 677420096 679517248 :=
  covers_six 677420096 256 4096 precision323 (by decide) (by decide) pass323.down

private def precision324 : ℕ := 0x2443333334435232332534354232232432632234352244323442322323423242242322352233333223242235322333332333533443343643244343323222333533242222332522324433323434332336443432326323352333234142432433244444332242333323344352332222324433363332233322532233242423344246
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass324 : PLift (vtest6 679517248 256 4096 precision324 = true) := ⟨by decide +kernel⟩
private theorem block324 : Covers 679517248 681614400 :=
  covers_six 679517248 256 4096 precision324 (by decide) (by decide) pass324.down

private def precision325 : ℕ := 0x3334224442223342223333243325332224342332335343523133413253332224352233322233239322622323223132334253233233423332524234324523223223333243432234435433432242233333463364233331342423332332233382322544333323333231534224332323332543234232232232424222333333223332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass325 : PLift (vtest6 681614400 256 4096 precision325 = true) := ⟨by decide +kernel⟩
private theorem block325 : Covers 681614400 683711552 :=
  covers_six 681614400 256 4096 precision325 (by decide) (by decide) pass325.down

private def precision326 : ℕ := 0x3233454423233233226333334323323343233353322223324343364253222244342622232331334322223222332223253533254352343224322333343252352353324323533354334324356242333444353523342323422443344222522233243424432222242151354232242332322232222323434313334332423232412321
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass326 : PLift (vtest6 683711552 256 4096 precision326 = true) := ⟨by decide +kernel⟩
private theorem block326 : Covers 683711552 685808704 :=
  covers_six 683711552 256 4096 precision326 (by decide) (by decide) pass326.down

private def precision327 : ℕ := 0x4432323533223133432332432313434233332573134442233333323314333244543332424324232332333442433332423124434324232332233632336222533234224343642445653423335245322263533535343222333333343333334532344633352444435363332223322426333442243332343424723253254323243333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass327 : PLift (vtest6 685808704 256 4096 precision327 = true) := ⟨by decide +kernel⟩
private theorem block327 : Covers 685808704 687905856 :=
  covers_six 685808704 256 4096 precision327 (by decide) (by decide) pass327.down

private def precision328 : ℕ := 0x3135233523222342333223322233544422424413332223324334433247232322344433362243222423343223252523332234322343383332432533424243333313253333213323342242532333236232363322333335433333433344239224533222323423234322453324345323343233442242534242453433542224233342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass328 : PLift (vtest6 687905856 256 4096 precision328 = true) := ⟨by decide +kernel⟩
private theorem block328 : Covers 687905856 690003008 :=
  covers_six 687905856 256 4096 precision328 (by decide) (by decide) pass328.down

private def precision329 : ℕ := 0x3323232222335332323332243322323222423434253233343332332722533532322235433242342533323135227443222382432322342332434333231322422233333334335444333443435133332434342424233234233324346345333432633432483334223343344323324535434443752733333423323422363543325234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass329 : PLift (vtest6 690003008 256 4096 precision329 = true) := ⟨by decide +kernel⟩
private theorem block329 : Covers 690003008 692100160 :=
  covers_six 690003008 256 4096 precision329 (by decide) (by decide) pass329.down

private def precision330 : ℕ := 0x3422432225243334333532233223233352322832422433423353322412363323224423442234233463432443243422432233242333224323423433334234332322232323224342332334545323224342152234322233444632332252252223334363432345223333543333334333244234433222331442425314233332334245
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass330 : PLift (vtest6 692100160 256 4096 precision330 = true) := ⟨by decide +kernel⟩
private theorem block330 : Covers 692100160 694197312 :=
  covers_six 692100160 256 4096 precision330 (by decide) (by decide) pass330.down

private def precision331 : ℕ := 0x3223246222533343232132312434334225333443323423242422332234432542332332336433222444524334324333234323224442433253344342472233334342523412333334358323343542346335533243444233323363545335222223282342432333534432222223232322323334332334443424342225322233324353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass331 : PLift (vtest6 694197312 256 4096 precision331 = true) := ⟨by decide +kernel⟩
private theorem block331 : Covers 694197312 696294464 :=
  covers_six 694197312 256 4096 precision331 (by decide) (by decide) pass331.down

private def precision332 : ℕ := 0x3245233232155224333232322422452533232423448544333231423522334354223452535253332442352323643323323243433225454433323223432523433323333523333223351222333722443372222433233333222422522322545332442322224432633234332244524364333534223124242342444146633423323533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass332 : PLift (vtest6 696294464 256 4096 precision332 = true) := ⟨by decide +kernel⟩
private theorem block332 : Covers 696294464 698391616 :=
  covers_six 696294464 256 4096 precision332 (by decide) (by decide) pass332.down

private def precision333 : ℕ := 0x2442214262332235425513323332323233424282344344334343252543224222323442424222422365314435224232533623322332423554214234222534322223432333232313333432422233243323234353234232343442232432623433432324343333523233532423243333333222333314343432532354223532232323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass333 : PLift (vtest6 698391616 256 4096 precision333 = true) := ⟨by decide +kernel⟩
private theorem block333 : Covers 698391616 700488768 :=
  covers_six 698391616 256 4096 precision333 (by decide) (by decide) pass333.down

private def precision334 : ℕ := 0x2334236323436242434332324323352334324424224523432442232333332322232223222422234243262334322332242232232243232262233235333233443333623444463233332333254443235124252322322236343433433253422425332433424241222432462532233334433222223234234324333333333523325223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass334 : PLift (vtest6 700488768 256 4096 precision334 = true) := ⟨by decide +kernel⟩
private theorem block334 : Covers 700488768 702585920 :=
  covers_six 700488768 256 4096 precision334 (by decide) (by decide) pass334.down

private def precision335 : ℕ := 0x4232213342223233323332122313325432343434322222253334224332432322232332533233222323233333343523413342332232374334323231323234234343343332325743243243442243232222223223222433533524332624234233234733343264332342236314333333333226253332243324243232424334344332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass335 : PLift (vtest6 702585920 256 4096 precision335 = true) := ⟨by decide +kernel⟩
private theorem block335 : Covers 702585920 704683072 :=
  covers_six 702585920 256 4096 precision335 (by decide) (by decide) pass335.down

private def precision336 : ℕ := 0x4233236233323422342322244423734342333233352534243334222233335333244322424425642234433322333344322333334363332353333622333242132223534474233333242223423344443332323252322333425243553334453322333233422253232623532344344232533423473233233354423213334323324323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass336 : PLift (vtest6 704683072 256 4096 precision336 = true) := ⟨by decide +kernel⟩
private theorem block336 : Covers 704683072 706780224 :=
  covers_six 704683072 256 4096 precision336 (by decide) (by decide) pass336.down

private def precision337 : ℕ := 0x5323353442222433223334342222424442323323232333422324426232232136525334122363422332333332232333222223431353343423433434242534532323343341233532333324345343413344755243222322232253362233222474253332243222332532422334333232233232325232222232336443333333342232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass337 : PLift (vtest6 706780224 256 4096 precision337 = true) := ⟨by decide +kernel⟩
private theorem block337 : Covers 706780224 708877376 :=
  covers_six 706780224 256 4096 precision337 (by decide) (by decide) pass337.down

private def precision338 : ℕ := 0x4332423323422542422534232224132233347361323224343433333324235222232352423363231264324233222524335233222343242352244233232234233544333253213143432542335534533323323333323232243232334343444522454333233223252343333424222334423343333244432254553432322332423333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass338 : PLift (vtest6 708877376 256 4096 precision338 = true) := ⟨by decide +kernel⟩
private theorem block338 : Covers 708877376 710974528 :=
  covers_six 708877376 256 4096 precision338 (by decide) (by decide) pass338.down

private def precision339 : ℕ := 0x3323223323323436442432342332242323343333242334423222411444232252324432232632422343423423433315324333244333332232313322353333133262326244323262513256445342322354532222352442233443333255322342243233423323224223342252345322242332474235344521433423235233324343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass339 : PLift (vtest6 710974528 256 4096 precision339 = true) := ⟨by decide +kernel⟩
private theorem block339 : Covers 710974528 713071680 :=
  covers_six 710974528 256 4096 precision339 (by decide) (by decide) pass339.down

private def precision340 : ℕ := 0x4232512342344315633351233222345444322832452334332224423235135332433332332123323233423333236433545233333333342562434335225522325233323355234332242232734343342433323532464533322253738554254233344253322533243342243352533433333322333633243232232343143223322342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass340 : PLift (vtest6 713071680 256 4096 precision340 = true) := ⟨by decide +kernel⟩
private theorem block340 : Covers 713071680 715168832 :=
  covers_six 713071680 256 4096 precision340 (by decide) (by decide) pass340.down

private def precision341 : ℕ := 0x2335223453432243322432436432243233232343443333232322542332343453452345424234233432223323344332242335254414232422433224444451322232233332313332323323243524333324532352332434523323243323435432324272433333342363232363346334222223332432723332432444344432623443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass341 : PLift (vtest6 715168832 256 4096 precision341 = true) := ⟨by decide +kernel⟩
private theorem block341 : Covers 715168832 717265984 :=
  covers_six 715168832 256 4096 precision341 (by decide) (by decide) pass341.down

private def precision342 : ℕ := 0x4222443233255333322232324344564233323342222614342233322322333241233224222532326322344232234233333424232223122341225332253432333242534325343333632222224233233523433232323425433363333236342333343533332434222244432422332342534333334435322431343223333442613232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass342 : PLift (vtest6 717265984 256 4096 precision342 = true) := ⟨by decide +kernel⟩
private theorem block342 : Covers 717265984 719363136 :=
  covers_six 717265984 256 4096 precision342 (by decide) (by decide) pass342.down

private def precision343 : ℕ := 0x3232433335452422334232223222333332543554323333533443343343224232432332334532334323253332443524235473434223223332422262423422332565323425433322354434433424242234522324355233333323222233443632345233432232434232542243322343233424245323332542325423213133535293
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass343 : PLift (vtest6 719363136 256 4096 precision343 = true) := ⟨by decide +kernel⟩
private theorem block343 : Covers 719363136 721460288 :=
  covers_six 719363136 256 4096 precision343 (by decide) (by decide) pass343.down

private def precision344 : ℕ := 0x2233442333332245442232224284242545233323242223324242242223232344444322444234323323423124363433322222343354333534232223232232232234243435323323343222524335423446222222333223343233434233324322312562433444352332222253524222323332253352324322432453324323333233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass344 : PLift (vtest6 721460288 256 4096 precision344 = true) := ⟨by decide +kernel⟩
private theorem block344 : Covers 721460288 723557440 :=
  covers_six 721460288 256 4096 precision344 (by decide) (by decide) pass344.down

private def precision345 : ℕ := 0x3244323433354222532223244453425432322332442252133333232244232235263222232334433225232233226243432235224432242322121233323223333433334123222232344444434322333332335324332224323223333223234432332323333343263433453334231253313553432332233532344424323222222323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass345 : PLift (vtest6 723557440 256 4096 precision345 = true) := ⟨by decide +kernel⟩
private theorem block345 : Covers 723557440 725654592 :=
  covers_six 723557440 256 4096 precision345 (by decide) (by decide) pass345.down

private def precision346 : ℕ := 0x2222236336433454333442513423444433332353232432321232252433445234422535332354135322443334342353333332433424254352223245422322433236324232334325452383234243323433233324235243333443324146525452332324423222333342335336242324422232342323352233323224322242242126
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass346 : PLift (vtest6 725654592 256 4096 precision346 = true) := ⟨by decide +kernel⟩
private theorem block346 : Covers 725654592 727751744 :=
  covers_six 725654592 256 4096 precision346 (by decide) (by decide) pass346.down

private def precision347 : ℕ := 0x2235423332334533233453532334532442333243323332334342323333332332222431541333335323334132234343424332322324362345323533233322332232424332532234264443333343443234334323223231434253332324223533223424233242232323535433357322443223322223223215422433432333323532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass347 : PLift (vtest6 727751744 256 4096 precision347 = true) := ⟨by decide +kernel⟩
private theorem block347 : Covers 727751744 729848896 :=
  covers_six 727751744 256 4096 precision347 (by decide) (by decide) pass347.down

private def precision348 : ℕ := 0x2322254333532433323413242223437323322345143333333325433543733323223322363243343232334232342343523424133433223344322443343433232234443432432443332223225426332223542132332322333535422325352333252333223431222337233332434334224232246362382315346333232333332242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass348 : PLift (vtest6 729848896 256 4096 precision348 = true) := ⟨by decide +kernel⟩
private theorem block348 : Covers 729848896 731946048 :=
  covers_six 729848896 256 4096 precision348 (by decide) (by decide) pass348.down

private def precision349 : ℕ := 0x4233424234324344422323342322422233422232244235324243334222332422444232243222333833132354433236382327322242333233224434222334122333234233233232313353542434342279433422432223224233242343333345323232224435332254333232323423343353342422333342422223433332533223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass349 : PLift (vtest6 731946048 256 4096 precision349 = true) := ⟨by decide +kernel⟩
private theorem block349 : Covers 731946048 734043200 :=
  covers_six 731946048 256 4096 precision349 (by decide) (by decide) pass349.down

private def precision350 : ℕ := 0x2422734223435432452333323223322333242233323222234532323342423243223334533334423232424244353343353443333482442343332342424923523332334534444242333424434333322323223242344423223324253333331432233325233223323322632342333722352324422343543432533351332352333242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass350 : PLift (vtest6 734043200 256 4096 precision350 = true) := ⟨by decide +kernel⟩
private theorem block350 : Covers 734043200 736140352 :=
  covers_six 734043200 256 4096 precision350 (by decide) (by decide) pass350.down

private def precision351 : ℕ := 0x3323223233334233324324343634334423223432322532253433324222321233434323232233323645433523243246334443235444233424433254222233412632352465533222232364334433234334442352224322443544224223442262222233423323243433233323333224333324224542322333223333334325321324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass351 : PLift (vtest6 736140352 256 4096 precision351 = true) := ⟨by decide +kernel⟩
private theorem block351 : Covers 736140352 738237504 :=
  covers_six 736140352 256 4096 precision351 (by decide) (by decide) pass351.down

private def precision352 : ℕ := 0x3433533322524423355233222145323433553333234333432333422242333333444332364223324353332345333543243234534424442424234232343323363344433322313324322232254253535234423332234322334241322423322355235823421435213223344322332242223233443233224222343323352324334234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass352 : PLift (vtest6 738237504 256 4096 precision352 = true) := ⟨by decide +kernel⟩
private theorem block352 : Covers 738237504 740334656 :=
  covers_six 738237504 256 4096 precision352 (by decide) (by decide) pass352.down

private def precision353 : ℕ := 0x2235333533456333224253452344331324522632342343232332342232252333333213243232133239342254332423235222435252523433332342332544123323232233423334222224233423224441433133353423242343422622323632342134435633242514243332432322343352333323322634363333232433325351
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass353 : PLift (vtest6 740334656 256 4096 precision353 = true) := ⟨by decide +kernel⟩
private theorem block353 : Covers 740334656 742431808 :=
  covers_six 740334656 256 4096 precision353 (by decide) (by decide) pass353.down

private def precision354 : ℕ := 0x3232223324362423224322126313232222442335333324542342233226433444532245433432362434443535463434352245234344243444353223364333223324233223233342234234232342522324322253424263442234334245352323244364243a23323343532342434432334534343233233424135325322233352222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass354 : PLift (vtest6 742431808 256 4096 precision354 = true) := ⟨by decide +kernel⟩
private theorem block354 : Covers 742431808 744528960 :=
  covers_six 742431808 256 4096 precision354 (by decide) (by decide) pass354.down

private def precision355 : ℕ := 0x3532323443252222333444234345322323433222442342312522333533222142233232322433224433223253223253322344322634323222243534633623425433334332324432124443432333333226433322343822124542523333323223442222445322333433233244223452332232332424334223434223222634212322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass355 : PLift (vtest6 744528960 256 4096 precision355 = true) := ⟨by decide +kernel⟩
private theorem block355 : Covers 744528960 746626112 :=
  covers_six 744528960 256 4096 precision355 (by decide) (by decide) pass355.down

private def precision356 : ℕ := 0x3123282554342234323323434232323334324222223323442334332563243343422232332235342323345233123232232322144432232433133233522342233324424444323224432432332325343433344434243326634436436234333233343423251235533243333222335442533233234523535543344333222322432222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass356 : PLift (vtest6 746626112 256 4096 precision356 = true) := ⟨by decide +kernel⟩
private theorem block356 : Covers 746626112 748723264 :=
  covers_six 746626112 256 4096 precision356 (by decide) (by decide) pass356.down

private def precision357 : ℕ := 0x3424432233242424244433334424334342323442343322333433222524226343322353223334523433532333324232532233324432133243224422523325433341333334332421473422224344242242334325334343323221332432432333682423224643434322333344333363253433222331275432433354232454232223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass357 : PLift (vtest6 748723264 256 4096 precision357 = true) := ⟨by decide +kernel⟩
private theorem block357 : Covers 748723264 750820416 :=
  covers_six 748723264 256 4096 precision357 (by decide) (by decide) pass357.down

private def precision358 : ℕ := 0x3353423231322434335331222323342442343332332452443221362222522332322324325332323333532333333433432333254446322435323232331442333344233233242423233333323233332254223234222452323215354423332242333343232522232223324363262312222333223226431233235334322222122235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass358 : PLift (vtest6 750820416 256 4096 precision358 = true) := ⟨by decide +kernel⟩
private theorem block358 : Covers 750820416 752917568 :=
  covers_six 750820416 256 4096 precision358 (by decide) (by decide) pass358.down

private def precision359 : ℕ := 0x3232523333432222355332273224244443323336434253333254323433344334333342223323253223224232342432323342343244264242423222254332332424452222325333345324325333325645324522223332652423633535332423243322133332234414333233533222523332434334232324328322342332322353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass359 : PLift (vtest6 752917568 256 4096 precision359 = true) := ⟨by decide +kernel⟩
private theorem block359 : Covers 752917568 755014720 :=
  covers_six 752917568 256 4096 precision359 (by decide) (by decide) pass359.down

private def precision360 : ℕ := 0x3342342422334333222323343282332323235322231324432244223542432553342322354235333353242231522325332224434423243324222243422412442244333323242122532422142422443332252335442235432434243246324223333423432345323334334332353533432344433343352343242343352323334234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass360 : PLift (vtest6 755014720 256 4096 precision360 = true) := ⟨by decide +kernel⟩
private theorem block360 : Covers 755014720 757111872 :=
  covers_six 755014720 256 4096 precision360 (by decide) (by decide) pass360.down

private def precision361 : ℕ := 0x2454234323326233545323523232353432224222143423322544332323224334233423534224243322333242343232334433332244323354432434333345431333333432334325222332332334242233523235353535343443533323222224333442344345233233335443432333442433425323242242233444422222523242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass361 : PLift (vtest6 757111872 256 4096 precision361 = true) := ⟨by decide +kernel⟩
private theorem block361 : Covers 757111872 759209024 :=
  covers_six 757111872 256 4096 precision361 (by decide) (by decide) pass361.down

private def precision362 : ℕ := 0x3332253553323133343225534121332243414243242222335333344232323223532444434343333333324234252222332432343352333542334323433223824332233322224242323324242342454443422212333222322342223232223334223343253442624233342343345232453443235235433242233224225233352222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass362 : PLift (vtest6 759209024 256 4096 precision362 = true) := ⟨by decide +kernel⟩
private theorem block362 : Covers 759209024 761306176 :=
  covers_six 759209024 256 4096 precision362 (by decide) (by decide) pass362.down

private def precision363 : ℕ := 0x4234232323333443432152332643332333322224334254233542744312346233422246422333422243323333513324434322634243324343334333432762433354223434343222426335122334243545232532332223345222433622322433232242632433345344442333363223333323333424322423242544332444543244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass363 : PLift (vtest6 761306176 256 4096 precision363 = true) := ⟨by decide +kernel⟩
private theorem block363 : Covers 761306176 763403328 :=
  covers_six 761306176 256 4096 precision363 (by decide) (by decide) pass363.down

private def precision364 : ℕ := 0x4223733334352343335323243342333447242331222333242431253343333254422335532223345234333334422222322622334524433423336333234333233343453353542323442335333221433333335222233322233232444453136243423232232344434132432233244232342424366142232434323234323442333235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass364 : PLift (vtest6 763403328 256 4096 precision364 = true) := ⟨by decide +kernel⟩
private theorem block364 : Covers 763403328 765500480 :=
  covers_six 763403328 256 4096 precision364 (by decide) (by decide) pass364.down

private def precision365 : ℕ := 0x5232233322443222222152333322434422325443434333334223222424335323433234643344323324233433223433322233322323332122232333324424544332432242222345334532334222132232324335433232453425335427334133433223455333333544822323242251232422523532242332432234133323253252
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass365 : PLift (vtest6 765500480 256 4096 precision365 = true) := ⟨by decide +kernel⟩
private theorem block365 : Covers 765500480 767597632 :=
  covers_six 765500480 256 4096 precision365 (by decide) (by decide) pass365.down

private def precision366 : ℕ := 0x2342343232232233514252335422335543443323246342532323322534333473253463343454234124332533232223423332232333442225343252453126423423223423336332343233243242423233232454133523245223423333452343423342553223322322233462333334322323324434342334423333322222233354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass366 : PLift (vtest6 767597632 256 4096 precision366 = true) := ⟨by decide +kernel⟩
private theorem block366 : Covers 767597632 769694784 :=
  covers_six 767597632 256 4096 precision366 (by decide) (by decide) pass366.down

private def precision367 : ℕ := 0x2342434235343233735322362233343242323422432223232224233311341432525363343353332221322343335524334233234324236323242433523434235432323222222322234423223323242233225233531332223423354233222244343353243342324325435322434333333232322543232442232233447451343433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass367 : PLift (vtest6 769694784 256 4096 precision367 = true) := ⟨by decide +kernel⟩
private theorem block367 : Covers 769694784 771791936 :=
  covers_six 769694784 256 4096 precision367 (by decide) (by decide) pass367.down

private def precision368 : ℕ := 0x3243124234322333322244223332236251314232224153254333223334232443433422222642325632323253433213323243464234435333334223332334424332444223326342314333223225442242242234454252442346333423432333233413342243342263323322334223332552334542347322332424423443333223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass368 : PLift (vtest6 771791936 256 4096 precision368 = true) := ⟨by decide +kernel⟩
private theorem block368 : Covers 771791936 773889088 :=
  covers_six 771791936 256 4096 precision368 (by decide) (by decide) pass368.down

private def precision369 : ℕ := 0x3124343222423333435333422444543332544352132224224546322332322422243233133443342225232423424255333332424652223322215242422232342243422233233333232223334222233222332223343332326222254526234544262323534324243434233332332322233365134344223371332543243353243345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass369 : PLift (vtest6 773889088 256 4096 precision369 = true) := ⟨by decide +kernel⟩
private theorem block369 : Covers 773889088 775986240 :=
  covers_six 773889088 256 4096 precision369 (by decide) (by decide) pass369.down

private def precision370 : ℕ := 0x2253343435251253223222253342322334353634333542233234243423534324344344233344323233344342444343233242443356334633334133324132243233434134332433653363243222435354522233222464441322333522433443555323423222223217343334323232323553242222444442346532332322234325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass370 : PLift (vtest6 775986240 256 4096 precision370 = true) := ⟨by decide +kernel⟩
private theorem block370 : Covers 775986240 778083392 :=
  covers_six 775986240 256 4096 precision370 (by decide) (by decide) pass370.down

private def precision371 : ℕ := 0x3233434324423244342233442624333333332453222332224342336332233233544345332334342333433523345244632232243243334423343324232122256343232334224423243353254342522224254422333432543234333223223332323434442322153423443133323322322324222135225123223323335333332333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass371 : PLift (vtest6 778083392 256 4096 precision371 = true) := ⟨by decide +kernel⟩
private theorem block371 : Covers 778083392 780180544 :=
  covers_six 778083392 256 4096 precision371 (by decide) (by decide) pass371.down

private def precision372 : ℕ := 0x3323334343362446232335423334232324524224236214432453436633213335323432423422424254223344263423333524535234243323324223422333234223255243221432142122233323233552533222233224432323243232434342473343263232423443422442233433443432443223434312335244333422423222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass372 : PLift (vtest6 780180544 256 4096 precision372 = true) := ⟨by decide +kernel⟩
private theorem block372 : Covers 780180544 782277696 :=
  covers_six 780180544 256 4096 precision372 (by decide) (by decide) pass372.down

private def precision373 : ℕ := 0x3422333222234422422343332332234322432533325263244342223334234326333332222432332424233332633243232242333213327454523322334334342353342343212223633354335213432434542233234233554342233324234233522324332273433533432233422334432432433332354232423243323142222333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass373 : PLift (vtest6 782277696 256 4096 precision373 = true) := ⟨by decide +kernel⟩
private theorem block373 : Covers 782277696 784374848 :=
  covers_six 782277696 256 4096 precision373 (by decide) (by decide) pass373.down

private def precision374 : ℕ := 0x3644432423422436243223344512432335234253423434258233332264323433342333443342334234525422323332323343254342343633434234234433433435433235335433232223242324342224352623343255323323335532221232233535222443434323322123354333352332234443344142231243233443425223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass374 : PLift (vtest6 784374848 256 4096 precision374 = true) := ⟨by decide +kernel⟩
private theorem block374 : Covers 784374848 786472000 :=
  covers_six 784374848 256 4096 precision374 (by decide) (by decide) pass374.down

private def precision375 : ℕ := 0x3233252323336342322242324436222336432432352232333233232233333232234332332242222332335243134333435332223322333654333333143712353142334435433232252252333212335335244323453323253623242232224233233422565222123433423333235233334214473333324323438232234541734325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass375 : PLift (vtest6 786472000 256 4096 precision375 = true) := ⟨by decide +kernel⟩
private theorem block375 : Covers 786472000 788569152 :=
  covers_six 786472000 256 4096 precision375 (by decide) (by decide) pass375.down

private def precision376 : ℕ := 0x2222223322532324322323323423234523454222241323324233322541334324323413432322424331336323344623255243224322213223343353234222323314353244262543223224324224233414323342324333352333323525333233332333233342342462433232332443245242324423222344232143224432243132
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass376 : PLift (vtest6 788569152 256 4096 precision376 = true) := ⟨by decide +kernel⟩
private theorem block376 : Covers 788569152 790666304 :=
  covers_six 788569152 256 4096 precision376 (by decide) (by decide) pass376.down

private def precision377 : ℕ := 0x4224224233423324333233433224532442334335234332334532233333622423344244242344333242352523234232243223232234233422334322434322334325342234232333233434325722322343332334442333235222334233452222423322534324652333334323342335513343223333833233333544334234242222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass377 : PLift (vtest6 790666304 256 4096 precision377 = true) := ⟨by decide +kernel⟩
private theorem block377 : Covers 790666304 792763456 :=
  covers_six 790666304 256 4096 precision377 (by decide) (by decide) pass377.down

private def precision378 : ℕ := 0x2323433433454225352345352443333222333523433333343242253425343323233344433534223333434233333343422432453332444223442332343342222535332334333323222432332343242224342342363234323334322823483343442225255223243334243234242422424232331322623332334322452325322442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass378 : PLift (vtest6 792763456 256 4096 precision378 = true) := ⟨by decide +kernel⟩
private theorem block378 : Covers 792763456 794860608 :=
  covers_six 792763456 256 4096 precision378 (by decide) (by decide) pass378.down

private def precision379 : ℕ := 0x2332443433233222343232323433323313353243332242342343263444122323253432224424532233333321332333334213332245224333215624432234333222222233442222234443222322232334232325322234324332453323322257353432324434334234332333423334243223333321333244322345332422232233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass379 : PLift (vtest6 794860608 256 4096 precision379 = true) := ⟨by decide +kernel⟩
private theorem block379 : Covers 794860608 796957760 :=
  covers_six 794860608 256 4096 precision379 (by decide) (by decide) pass379.down

private def precision380 : ℕ := 0x4224343333342223343263333453333343332223325462232232332523223423343323434432233242332332443335234354232443524322435323372332325252425232353422344333542233424342224232224422242223423544432332432324242433442323325342333333433352252424333223335232732335423333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass380 : PLift (vtest6 796957760 256 4096 precision380 = true) := ⟨by decide +kernel⟩
private theorem block380 : Covers 796957760 799054912 :=
  covers_six 796957760 256 4096 precision380 (by decide) (by decide) pass380.down

private def precision381 : ℕ := 0x2233326223222324232332232323322245243423423533322423323334443552232334334263233322343343322233433243422233323353432524334422342324443442344334333333332242324133342234321223224342222326632332332253352423222252553445322242242335232234563233232325426333645344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass381 : PLift (vtest6 799054912 256 4096 precision381 = true) := ⟨by decide +kernel⟩
private theorem block381 : Covers 799054912 801152064 :=
  covers_six 799054912 256 4096 precision381 (by decide) (by decide) pass381.down

private def precision382 : ℕ := 0x4532352322332332244424332332233223242222224431327223523223222343523333243523322524436342223432343324234473253322333534323354262442342435276224232243323333632324222236524435333444332432332442432332223242332332252433533252335225444123233333435423285633233235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass382 : PLift (vtest6 801152064 256 4096 precision382 = true) := ⟨by decide +kernel⟩
private theorem block382 : Covers 801152064 803249216 :=
  covers_six 801152064 256 4096 precision382 (by decide) (by decide) pass382.down

private def precision383 : ℕ := 0x4323432333243223332343332414352464233333332432324422423233122232353434233343523234372422343324322323332434431362422423323222334422325432333322343522332453223632425352233442353432362343224334613332534233363223522223354243252252244423323243236325223323443232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass383 : PLift (vtest6 803249216 256 4096 precision383 = true) := ⟨by decide +kernel⟩
private theorem block383 : Covers 803249216 805346368 :=
  covers_six 803249216 256 4096 precision383 (by decide) (by decide) pass383.down

private def precision384 : ℕ := 0x3345233433334534153242433246331242331234444232224251232423325223326422242235424333254233342244323642444633323434233433237224234334234324334242353234333331322356242245422362222422432223443243331522334223443244232542343322452333342322233233324533143233344423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass384 : PLift (vtest6 805346368 256 4096 precision384 = true) := ⟨by decide +kernel⟩
private theorem block384 : Covers 805346368 807443520 :=
  covers_six 805346368 256 4096 precision384 (by decide) (by decide) pass384.down

private def precision385 : ℕ := 0x3242234212343364335234343232243334243343346214544313332335233335425222232423442233332533342324443223325433343423432333423234344322436333242442534234332224334224354241224423442343534244532324344333224233454332325243333333334234432134432323234442232332443532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass385 : PLift (vtest6 807443520 256 4096 precision385 = true) := ⟨by decide +kernel⟩
private theorem block385 : Covers 807443520 809540672 :=
  covers_six 807443520 256 4096 precision385 (by decide) (by decide) pass385.down

private def precision386 : ℕ := 0x2243324243333322343333232343245523335333343633122233124563433224322322416553543321323624324443233423434332312424225335243333324233236323274442523233433234234332423262443335232433344322333522233234222232332214247232443433333453334444245334336241254334234334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass386 : PLift (vtest6 809540672 256 4096 precision386 = true) := ⟨by decide +kernel⟩
private theorem block386 : Covers 809540672 811637824 :=
  covers_six 809540672 256 4096 precision386 (by decide) (by decide) pass386.down

private def precision387 : ℕ := 0x3335344325354323324232323324433243242254444253343474273236435355235432325353333333323352234435243323333133342323353335233533433223332222423333224373233532344322343352332224353365544423233322232243733233342433132424443321433333322332245353233253263333354323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass387 : PLift (vtest6 811637824 256 4096 precision387 = true) := ⟨by decide +kernel⟩
private theorem block387 : Covers 811637824 813734976 :=
  covers_six 811637824 256 4096 precision387 (by decide) (by decide) pass387.down

private def precision388 : ℕ := 0x2333233223323535242352333453341423434355344233512333424323334234332453342124342524223322534543413234242233232243364323233233422425423222222324324423433225233333522324352433324236322323323123243432332522353223323443434443333553232563235322233432324423522232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass388 : PLift (vtest6 813734976 256 4096 precision388 = true) := ⟨by decide +kernel⟩
private theorem block388 : Covers 813734976 815832128 :=
  covers_six 813734976 256 4096 precision388 (by decide) (by decide) pass388.down

private def precision389 : ℕ := 0x523532333433233434333234225433324332332244222332333232232224134335321443232322423465333243427223323333223322223422343224613244234223332a332334222535333332563234632234333333323223533535222233345324352232322462224333432522333443427433332223334323233222243222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass389 : PLift (vtest6 815832128 256 4096 precision389 = true) := ⟨by decide +kernel⟩
private theorem block389 : Covers 815832128 817929280 :=
  covers_six 815832128 256 4096 precision389 (by decide) (by decide) pass389.down

private def precision390 : ℕ := 0x3423232325444233324324223232433423242223234243222335425334346532274222255323262233434442234222344335352342353223225244332233436334433532124222223223225632333323437323224236213233232246333265344243222344233173423226233542343322433332343333453222232354422333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass390 : PLift (vtest6 817929280 256 4096 precision390 = true) := ⟨by decide +kernel⟩
private theorem block390 : Covers 817929280 820026432 :=
  covers_six 817929280 256 4096 precision390 (by decide) (by decide) pass390.down

private def precision391 : ℕ := 0x2221344234221333324433323312243342425233133323332222334343324443232342323334333332333232323223433243232233353232325234322333224243223232243232323333523243251535343234322352375262244513243233426422253622323727542242334434244432432425332343333334342344327532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass391 : PLift (vtest6 820026432 256 4096 precision391 = true) := ⟨by decide +kernel⟩
private theorem block391 : Covers 820026432 822123584 :=
  covers_six 820026432 256 4096 precision391 (by decide) (by decide) pass391.down

private def precision392 : ℕ := 0x2333224343324435443335324342333632333423633333233123222234242535332523223333243332523223643341432435622323423244342234323233222623332224322232324322244223433333233214542343433424443334335232333333334331453424244432233432233232426225235343174355322224244434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass392 : PLift (vtest6 822123584 256 4096 precision392 = true) := ⟨by decide +kernel⟩
private theorem block392 : Covers 822123584 824220736 :=
  covers_six 822123584 256 4096 precision392 (by decide) (by decide) pass392.down

private def precision393 : ℕ := 0x6435433345253334233334222233243433225333335533233254343224345223236353322323322244332533333332224332253322223332223444423375322323222323232442333334424133124233332523243334345232233222335233354232222233233423333343333354443323433224752322332233343323522332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass393 : PLift (vtest6 824220736 256 4096 precision393 = true) := ⟨by decide +kernel⟩
private theorem block393 : Covers 824220736 826317888 :=
  covers_six 824220736 256 4096 precision393 (by decide) (by decide) pass393.down

private def precision394 : ℕ := 0x5526333322224333322224243423243333422323282243353434322324323333654532442243325332536322352323332643323244334254543232433356333222323525336232333625222432334343534323333322222443343333454243243322334323334223436323322144244325331245433334226342334242645274
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass394 : PLift (vtest6 826317888 256 4096 precision394 = true) := ⟨by decide +kernel⟩
private theorem block394 : Covers 826317888 828415040 :=
  covers_six 826317888 256 4096 precision394 (by decide) (by decide) pass394.down

private def precision395 : ℕ := 0x4241326335433321423322233233223325432473233224434244333574231326523532225333353213233422242342233534343322433322323232233324442343222242255322232322233424424313153243423222334224243334322374334236432431332342444223344422422442424332323243354233324412423343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass395 : PLift (vtest6 828415040 256 4096 precision395 = true) := ⟨by decide +kernel⟩
private theorem block395 : Covers 828415040 830512192 :=
  covers_six 828415040 256 4096 precision395 (by decide) (by decide) pass395.down

private def precision396 : ℕ := 0x6333622423223341324242622532332333243323232622262333232434542232243424335332332432633355332422663353232433322224324242234433525334234224313333223323232343324433531433313322331343242525332234431433333342345255224225442235332332224332234237533232333222433312
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass396 : PLift (vtest6 830512192 256 4096 precision396 = true) := ⟨by decide +kernel⟩
private theorem block396 : Covers 830512192 832609344 :=
  covers_six 830512192 256 4096 precision396 (by decide) (by decide) pass396.down

private def precision397 : ℕ := 0x4232144352234243332433435424231245332332422233243434244323323335333321224433222333332322453332134362436132343443333322252245533355433234343362223322432252333432232333212342633242443234437233523422232424332324344566333443435324454361333342443332332324232333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass397 : PLift (vtest6 832609344 256 4096 precision397 = true) := ⟨by decide +kernel⟩
private theorem block397 : Covers 832609344 834706496 :=
  covers_six 832609344 256 4096 precision397 (by decide) (by decide) pass397.down

private def precision398 : ℕ := 0x2232223333254434223332343232253423522233334243254343233464433224423322231225232333334322252422234322435322224332223632323332334333433325333234233223332252234333446222352332422222212233142243532443422323332324333454352334123535424343533344333233133443253243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass398 : PLift (vtest6 834706496 256 4096 precision398 = true) := ⟨by decide +kernel⟩
private theorem block398 : Covers 834706496 836803648 :=
  covers_six 834706496 256 4096 precision398 (by decide) (by decide) pass398.down

private def precision399 : ℕ := 0x2443323352323343322332432422323254243455232233342432322423333433424252534443333533443323322243322224342336243342342332243431324332256352422353334622423232322364332233122242335242344135333463223322332343223222342244342343522232264342233323322243443143332433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass399 : PLift (vtest6 836803648 256 4096 precision399 = true) := ⟨by decide +kernel⟩
private theorem block399 : Covers 836803648 838900800 :=
  covers_six 836803648 256 4096 precision399 (by decide) (by decide) pass399.down

private def precision400 : ℕ := 0x2325364232233453213344254443533243424322364322223453331323252324243533343322325323232434223233423332342422345322444323322323225343232423522432244232223343333357251233222333323332552246462444323434334264443333452234224334236332332332423233224353453334225331
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass400 : PLift (vtest6 838900800 256 4096 precision400 = true) := ⟨by decide +kernel⟩
private theorem block400 : Covers 838900800 840997952 :=
  covers_six 838900800 256 4096 precision400 (by decide) (by decide) pass400.down

private def precision401 : ℕ := 0x33224344333243343223322334372343223332342223234254323423332242534432233343322423462232232232343223345243422132423342222233323533333434223232333223232334433343532342336223c2332322544242332363654352332422324433443234322323233332222233222323342355432323332153
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass401 : PLift (vtest6 840997952 256 4096 precision401 = true) := ⟨by decide +kernel⟩
private theorem block401 : Covers 840997952 843095104 :=
  covers_six 840997952 256 4096 precision401 (by decide) (by decide) pass401.down

private def precision402 : ℕ := 0x4233322334443334322234353325524423223332323333233433552343453245632344233332342232533332442435333223223233422212332433333332434432333343232224334343323232333323322524522362235433446343324233235323433242225233243332444346432433414352222324241253233334243653
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass402 : PLift (vtest6 843095104 256 4096 precision402 = true) := ⟨by decide +kernel⟩
private theorem block402 : Covers 843095104 845192256 :=
  covers_six 843095104 256 4096 precision402 (by decide) (by decide) pass402.down

private def precision403 : ℕ := 0x3234344435343434322243263212432253524232243343424444333435324333333423122312233323332434553222334336433252334635223543334242441524343322332323344225423242433425242423235223344544334232334424322335346214322343323243523332323834343333233322243714233322334224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass403 : PLift (vtest6 845192256 256 4096 precision403 = true) := ⟨by decide +kernel⟩
private theorem block403 : Covers 845192256 847289408 :=
  covers_six 845192256 256 4096 precision403 (by decide) (by decide) pass403.down

private def precision404 : ℕ := 0x3425312423233322454342223244434522233523232544213432242233223324532232134323233432333232245341343244234313333233354224223243343337646325223232212232323325132334523322232334425325624434442333343432433242233324324533322434323423223222222643334333324344333332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass404 : PLift (vtest6 847289408 256 4096 precision404 = true) := ⟨by decide +kernel⟩
private theorem block404 : Covers 847289408 849386560 :=
  covers_six 847289408 256 4096 precision404 (by decide) (by decide) pass404.down

private def precision405 : ℕ := 0x2324422323343323323332332623222222343323245245232242223434233433253324432323363343332633344233424233232333444232322234124322444253633232443344333242135323324222443323542422332434342352332342233336242445243244342343952343243334232322423222533434423232323243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass405 : PLift (vtest6 849386560 256 4096 precision405 = true) := ⟨by decide +kernel⟩
private theorem block405 : Covers 849386560 851483712 :=
  covers_six 849386560 256 4096 precision405 (by decide) (by decide) pass405.down

private def precision406 : ℕ := 0x2233333324353523334324322442334323344245333344174522453424243334242222424333242254343532523433334322333252322232243331533433365423233234343343242431334332342244435332333413542433333342223222325224254433232233232333623744242323323542342232424332433332232534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass406 : PLift (vtest6 851483712 256 4096 precision406 = true) := ⟨by decide +kernel⟩
private theorem block406 : Covers 851483712 853580864 :=
  covers_six 851483712 256 4096 precision406 (by decide) (by decide) pass406.down

private def precision407 : ℕ := 0x3324323333544333534323522323323444363322334322343522343333335434332214273553123422431633143243342133342322243223422342234522423223253244243332334233223424232231423325443442334222432425334233232333334242423333634433332433233534333232331524224222532342442323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass407 : PLift (vtest6 853580864 256 4096 precision407 = true) := ⟨by decide +kernel⟩
private theorem block407 : Covers 853580864 855678016 :=
  covers_six 853580864 256 4096 precision407 (by decide) (by decide) pass407.down

private def precision408 : ℕ := 0x3233322333336423233334222333444323222333332433234432423222233234353343323332232334342232226223334322333245344333233331352322224422242322631344354235322332333222342253224326533222253323433453224213223233233124244242443544432344333245323345242341333523536422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass408 : PLift (vtest6 855678016 256 4096 precision408 = true) := ⟨by decide +kernel⟩
private theorem block408 : Covers 855678016 857775168 :=
  covers_six 855678016 256 4096 precision408 (by decide) (by decide) pass408.down

private def precision409 : ℕ := 0x4222433434333433342322324222253443334425225333244243343343223222333424223245445523323454414333334541244244223332433324222332443324423243342322223342422524443354454357332235223322232232134342223344332344433322333332222323233223454434333333223224432323327323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass409 : PLift (vtest6 857775168 256 4096 precision409 = true) := ⟨by decide +kernel⟩
private theorem block409 : Covers 857775168 859872320 :=
  covers_six 857775168 256 4096 precision409 (by decide) (by decide) pass409.down

private def precision410 : ℕ := 0x2252336242324322234232242334232421434334232433345252237222444213233443324333323352322243332423433323244553453333423234234424214633253233123232353243622222254222234556232323422333432524222333222327532433324342323332223322333343633432343436332232343243223331
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass410 : PLift (vtest6 859872320 256 4096 precision410 = true) := ⟨by decide +kernel⟩
private theorem block410 : Covers 859872320 861969472 :=
  covers_six 859872320 256 4096 precision410 (by decide) (by decide) pass410.down

private def precision411 : ℕ := 0x3224223634333233322314444333263343332325233432354622333432324533353434253433352422231333243244422352233333223412322422334423223442543333323234324222353323452433453342333332335338422232324323333314235533433432222323243322332422332433233424242132322322332453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass411 : PLift (vtest6 861969472 256 4096 precision411 = true) := ⟨by decide +kernel⟩
private theorem block411 : Covers 861969472 864066624 :=
  covers_six 861969472 256 4096 precision411 (by decide) (by decide) pass411.down

private def precision412 : ℕ := 0x2213452233335243542255323322342242525342323324335462322243134232433333523633442323438352323232313443453323242334553224324422222242233343453322333734524333454434152232532142237525325322322135325124232443333454112242352332222323243232122232224433322225432333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass412 : PLift (vtest6 864066624 256 4096 precision412 = true) := ⟨by decide +kernel⟩
private theorem block412 : Covers 864066624 866163776 :=
  covers_six 864066624 256 4096 precision412 (by decide) (by decide) pass412.down

private def precision413 : ℕ := 0x3354223224332324222326323432434242222413424322543337324432433224333432233432333245333332334223282232123433253242422533333633363433332523243423325323323334423435633323223623344222326333236335352134323633325433222332345342222333423223335333234452435323223334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass413 : PLift (vtest6 866163776 256 4096 precision413 = true) := ⟨by decide +kernel⟩
private theorem block413 : Covers 866163776 868260928 :=
  covers_six 866163776 256 4096 precision413 (by decide) (by decide) pass413.down

private def precision414 : ℕ := 0x3442222336313243333323242532233524433334333315333323234223323242432426532343223343332343234223362232333333342232532343242335444532334322326422343324253524233223234332323332223232424532332333332422432333342334354223552333234334233232324322433252243254362252
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass414 : PLift (vtest6 868260928 256 4096 precision414 = true) := ⟨by decide +kernel⟩
private theorem block414 : Covers 868260928 870358080 :=
  covers_six 868260928 256 4096 precision414 (by decide) (by decide) pass414.down

private def precision415 : ℕ := 0x4223226342323433235222422334444236233332326233234323442233334224332553332435542224222324332212323333244632433234332323133323223252323424333273323433244435223341333343132235333443623433344345232233463243233523423354341323392423333543242232443333234223323424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass415 : PLift (vtest6 870358080 256 4096 precision415 = true) := ⟨by decide +kernel⟩
private theorem block415 : Covers 870358080 872455232 :=
  covers_six 870358080 256 4096 precision415 (by decide) (by decide) pass415.down

private def precision416 : ℕ := 0x4233253324423333332443523532232233342242262335343233363323324323432214232344423253643233443433313232223313432242222343323324425234236253324422242233334333333424233435234722422333134233522433425322425423533233432433432442734135332433334445342644443243333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass416 : PLift (vtest6 872455232 256 4096 precision416 = true) := ⟨by decide +kernel⟩
private theorem block416 : Covers 872455232 874552384 :=
  covers_six 872455232 256 4096 precision416 (by decide) (by decide) pass416.down

private def precision417 : ℕ := 0x4353442444242223336325254234322333222523525332324322232222214322222433432635332222333332463333334433562422553354634332332232322322244334325422343323422241524323234343242335262323452223223352348324333222323332244353423325133432422434234332332323233343432234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass417 : PLift (vtest6 874552384 256 4096 precision417 = true) := ⟨by decide +kernel⟩
private theorem block417 : Covers 874552384 876649536 :=
  covers_six 874552384 256 4096 precision417 (by decide) (by decide) pass417.down

private def precision418 : ℕ := 0x2523422243242434225233225532224434322133322224232222523223223323323334344133623223334422423422324433323232324323626324233352223323424344342344433332343343143322232227332333432342273335324253422212222242422324223443333234445332233334343433434344142334325343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass418 : PLift (vtest6 876649536 256 4096 precision418 = true) := ⟨by decide +kernel⟩
private theorem block418 : Covers 876649536 878746688 :=
  covers_six 876649536 256 4096 precision418 (by decide) (by decide) pass418.down

private def precision419 : ℕ := 0x3234335342323442122344335342234833343242325232433535453252382634332223422423443234443252325332312232443333532332423355333433332234333324222342345342334334323421232233353233321232222536233323424252243442222341356343436624332322455331344433424233422325222233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass419 : PLift (vtest6 878746688 256 4096 precision419 = true) := ⟨by decide +kernel⟩
private theorem block419 : Covers 878746688 880843840 :=
  covers_six 878746688 256 4096 precision419 (by decide) (by decide) pass419.down

private def precision420 : ℕ := 0x2421225433242222232225533333433326433322432254332331224223433335332232332333222343334342334434424332283333322224333422333332342343442432235333433342433322232333242224325192233345622323434232454322622234344422532235233232332223232333333332242123363223235232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass420 : PLift (vtest6 880843840 256 4096 precision420 = true) := ⟨by decide +kernel⟩
private theorem block420 : Covers 880843840 882940992 :=
  covers_six 880843840 256 4096 precision420 (by decide) (by decide) pass420.down

private def precision421 : ℕ := 0x3225425322324442334312232423242332233243343236222233234344243333342423545323533233224423434355354434342342622223323243343233353334324524222353224433444323422422325231213533321333343345356453333433224343342323523335452223234332352422233323533232243332233435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass421 : PLift (vtest6 882940992 256 4096 precision421 = true) := ⟨by decide +kernel⟩
private theorem block421 : Covers 882940992 885038144 :=
  covers_six 882940992 256 4096 precision421 (by decide) (by decide) pass421.down

private def precision422 : ℕ := 0x2332373434322322425332222433363333323213333523254326222323332333334433322432342545433332444352233425333363333223335336222352233223423532423643422334335432521222324322353223233324232333253233232353322333213223332332435214234322256333233434242323433333222422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass422 : PLift (vtest6 885038144 256 4096 precision422 = true) := ⟨by decide +kernel⟩
private theorem block422 : Covers 885038144 887135296 :=
  covers_six 885038144 256 4096 precision422 (by decide) (by decide) pass422.down

private def precision423 : ℕ := 0x5624231142333222253234212344323634231233324343343422533322632452222534433442323321433323332232434242233353333223223332634432232442322222443342444333643433242432322333333253333424233341343343363241233334324124214345244231534243235423332334433234324432343623
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass423 : PLift (vtest6 887135296 256 4096 precision423 = true) := ⟨by decide +kernel⟩
private theorem block423 : Covers 887135296 889232448 :=
  covers_six 887135296 256 4096 precision423 (by decide) (by decide) pass423.down

private def precision424 : ℕ := 0x4242333232423424622243233353623433322342424532224443342424123423334232352333233223334232422333332334234242236625323324331224232423433333233522333233232358332522345234234623224433333233342332234622442343222223443364332242344523344323452233456547357343424333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass424 : PLift (vtest6 889232448 256 4096 precision424 = true) := ⟨by decide +kernel⟩
private theorem block424 : Covers 889232448 891329600 :=
  covers_six 889232448 256 4096 precision424 (by decide) (by decide) pass424.down

private def precision425 : ℕ := 0x3264213333423434252233333543333623233533442433333335223521334234232243232632263334332452222233342224322237442533226422223344232243333734235323233523234334222332432222232233336431223324434232323343234533233432353233224335234633435232444353222423233434343442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass425 : PLift (vtest6 891329600 256 4096 precision425 = true) := ⟨by decide +kernel⟩
private theorem block425 : Covers 891329600 893426752 :=
  covers_six 891329600 256 4096 precision425 (by decide) (by decide) pass425.down

private def precision426 : ℕ := 0x2322342453332344425272233242233334512243344626213252424323233413323242433244433533533213243323334223322243233322342323233332233423233343544434333222534225232333226352332333323232444533733224135332343233222333333533453335243323253213232535323342323244232334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass426 : PLift (vtest6 893426752 256 4096 precision426 = true) := ⟨by decide +kernel⟩
private theorem block426 : Covers 893426752 895523904 :=
  covers_six 893426752 256 4096 precision426 (by decide) (by decide) pass426.down

private def precision427 : ℕ := 0x4322424333353222335323333332243243244143424342323353144124335345334324221423353645444425333432422223342223324433231433233272367432322334225334423442332322335233342224322423262333533333245333225312434436322333233333344332333333343342224435332343226322324334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass427 : PLift (vtest6 895523904 256 4096 precision427 = true) := ⟨by decide +kernel⟩
private theorem block427 : Covers 895523904 897621056 :=
  covers_six 895523904 256 4096 precision427 (by decide) (by decide) pass427.down

private def precision428 : ℕ := 0x2534323233422433523534333322332323444253232333323232243424432434232433313223232323253323332232532322422335324222333133333422152233333423522333244642333423335333323243222434323534312352142234434434343352622335332223443443332453235334432443233242232423333523
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass428 : PLift (vtest6 897621056 256 4096 precision428 = true) := ⟨by decide +kernel⟩
private theorem block428 : Covers 897621056 899718208 :=
  covers_six 897621056 256 4096 precision428 (by decide) (by decide) pass428.down

private def precision429 : ℕ := 0x2432423443232223422522442244322325434542332235442332342424243434242331233344235323333336333234325443222223443332434262332312334222234343433443332136232333223233225433233343353323223234323344323344436432442324342222334232233432332353324316223333324252242323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass429 : PLift (vtest6 899718208 256 4096 precision429 = true) := ⟨by decide +kernel⟩
private theorem block429 : Covers 899718208 901815360 :=
  covers_six 899718208 256 4096 precision429 (by decide) (by decide) pass429.down

private def precision430 : ℕ := 0x4426233333342533344353333263333422324263352332424251333634323422253342423325222423223422433233233423323442343233334232333252442633222443222434433344333414323233322334324334333422225332324425332532232245223333424346352334362223341223524624223532233222433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass430 : PLift (vtest6 901815360 256 4096 precision430 = true) := ⟨by decide +kernel⟩
private theorem block430 : Covers 901815360 903912512 :=
  covers_six 901815360 256 4096 precision430 (by decide) (by decide) pass430.down

private def precision431 : ℕ := 0x6333332222333242432244343324233232348843244223242422242342435232232323222222323433222333333423222142343446325333412332222345423423323332243334333325322323332332433252333323353553332332324332246222323224234433322332432433433243453254323443422232224343233743
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass431 : PLift (vtest6 903912512 256 4096 precision431 = true) := ⟨by decide +kernel⟩
private theorem block431 : Covers 903912512 906009664 :=
  covers_six 903912512 256 4096 precision431 (by decide) (by decide) pass431.down

private def precision432 : ℕ := 0x2232445432422352222533323224222243543343753223422444334234243331233632553244223242324354322223534243423224222243332432344443354223343433323343422334233365422334323343525545442333223353223244223253323333225224324244234224322432324234334233343322332422231322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass432 : PLift (vtest6 906009664 256 4096 precision432 = true) := ⟨by decide +kernel⟩
private theorem block432 : Covers 906009664 908106816 :=
  covers_six 906009664 256 4096 precision432 (by decide) (by decide) pass432.down

private def precision433 : ℕ := 0x4243344322422441223536324323321353222244432222445223333444254332354422423343243323342333542334324226533424322222323822243422326334232442433434443324262232255234244342225322443721432334425245432333733322332423323323233232742322233352423532423523335426423233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass433 : PLift (vtest6 908106816 256 4096 precision433 = true) := ⟨by decide +kernel⟩
private theorem block433 : Covers 908106816 910203968 :=
  covers_six 908106816 256 4096 precision433 (by decide) (by decide) pass433.down

private def precision434 : ℕ := 0x3425232243332122333242234322243224343435236443223233323326233222422332723343534332332724433433743444536332433344432333313432334342343233314342233222233253343333733425332223244344223423454332322243232343253333333333233222423232423425313434352343232242523323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass434 : PLift (vtest6 910203968 256 4096 precision434 = true) := ⟨by decide +kernel⟩
private theorem block434 : Covers 910203968 912301120 :=
  covers_six 910203968 256 4096 precision434 (by decide) (by decide) pass434.down

private def precision435 : ℕ := 0x2432134242322224433342233424222232314432333223424335343333223453424422244422372222223552222232523322322333724343243242242232232133352222426322242452213424342234324331237233432432323234232524433122223243322358133554212343325221322433254344222323536342235332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass435 : PLift (vtest6 912301120 256 4096 precision435 = true) := ⟨by decide +kernel⟩
private theorem block435 : Covers 912301120 914398272 :=
  covers_six 912301120 256 4096 precision435 (by decide) (by decide) pass435.down

private def precision436 : ℕ := 0x3234322533542224242324415242844232333443233233223334342632442344345523232244324233323222327333222544242423542343222354273223224523244142341332343633343432453352233423325234324323254323312433331337334232322333435433242424243345433332333323223443222232334238
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass436 : PLift (vtest6 914398272 256 4096 precision436 = true) := ⟨by decide +kernel⟩
private theorem block436 : Covers 914398272 916495424 :=
  covers_six 914398272 256 4096 precision436 (by decide) (by decide) pass436.down

private def precision437 : ℕ := 0x4315334333254244535323433424222233524432234335233333326424422424424324623332323252324233333434453331242424234244333443234533432732433324223223223333232353442322424434235444323323434322423423431243325422232322532332323432472243223222332332252333243322323335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass437 : PLift (vtest6 916495424 256 4096 precision437 = true) := ⟨by decide +kernel⟩
private theorem block437 : Covers 916495424 918592576 :=
  covers_six 916495424 256 4096 precision437 (by decide) (by decide) pass437.down

private def precision438 : ℕ := 0x4225274333332332526544353313233313432222223253222222334223432222335254333343223232333222232323322142233312324223233443433424232235341333433232446434442242442333222232532435331332323342236432232432253332442233324153322334224342343242242233744333122323323345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass438 : PLift (vtest6 918592576 256 4096 precision438 = true) := ⟨by decide +kernel⟩
private theorem block438 : Covers 918592576 920689728 :=
  covers_six 918592576 256 4096 precision438 (by decide) (by decide) pass438.down

private def precision439 : ℕ := 0x3543344323424353243457232243335543433233533336324222234223223235535223334323232312334242435233232535324545443324243244324244222426333353443333433242322222345252455423254332453232355332345452232321533327343333242332233332213263223223383333223543632222233223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass439 : PLift (vtest6 920689728 256 4096 precision439 = true) := ⟨by decide +kernel⟩
private theorem block439 : Covers 920689728 922786880 :=
  covers_six 920689728 256 4096 precision439 (by decide) (by decide) pass439.down

private def precision440 : ℕ := 0x3343532424344333533333232231344634335553422332233332365446232216242224333235436423544324432331324324443233223326443244332241434324333235532243322233233534223633341431212332332242333225343434334233342313232245352723534222242323233433324333423312433485353232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass440 : PLift (vtest6 922786880 256 4096 precision440 = true) := ⟨by decide +kernel⟩
private theorem block440 : Covers 922786880 924884032 :=
  covers_six 922786880 256 4096 precision440 (by decide) (by decide) pass440.down

private def precision441 : ℕ := 0x2342433214232333222331216224334345233332234643263333233322342523233322353244243433243323224545332232343233243125422255233332233544433353233425433323333363223231243332534242344343442546222233534343254374442323423234633344422332323227224632322343144324232333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass441 : PLift (vtest6 924884032 256 4096 precision441 = true) := ⟨by decide +kernel⟩
private theorem block441 : Covers 924884032 926981184 :=
  covers_six 924884032 256 4096 precision441 (by decide) (by decide) pass441.down

private def precision442 : ℕ := 0x4323324532332234213532353223422343242445243363333214233343233222233243323233234333233332242344333333332233243533333624322332333323342233234533523222245433473264333363242432234243532843242235434363223224223435322312332444342343333234531232342343334325342324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass442 : PLift (vtest6 926981184 256 4096 precision442 = true) := ⟨by decide +kernel⟩
private theorem block442 : Covers 926981184 929078336 :=
  covers_six 926981184 256 4096 precision442 (by decide) (by decide) pass442.down

private def precision443 : ℕ := 0x3322342332223253243333333323223643332323222323424223233464352524232344324332334344254452353233234222323235323233343433323533433243332232232332332333153253222234443423332234432332232243233353233233223432243523224323232533433322323313323242332433323232345442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass443 : PLift (vtest6 929078336 256 4096 precision443 = true) := ⟨by decide +kernel⟩
private theorem block443 : Covers 929078336 931175488 :=
  covers_six 929078336 256 4096 precision443 (by decide) (by decide) pass443.down

private def precision444 : ℕ := 0x7343332222222421253432332424533442442225243333423323333823223342332432425323242232354442422334254265332243313264333343423422334444222344433442333322233244224233232233233422343244312334233233642723323132335223245434243324242324242364443223334322223422223443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass444 : PLift (vtest6 931175488 256 4096 precision444 = true) := ⟨by decide +kernel⟩
private theorem block444 : Covers 931175488 933272640 :=
  covers_six 931175488 256 4096 precision444 (by decide) (by decide) pass444.down

private def precision445 : ℕ := 0x3335234263222233222354434433253332332424236525432332332353324333323234225221333224334222256342332326532335223322232423232373252332423333443424252334342243322533344523333234257342313323223325423552323443313432223234453324433453324235323233343353253332422542
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass445 : PLift (vtest6 933272640 256 4096 precision445 = true) := ⟨by decide +kernel⟩
private theorem block445 : Covers 933272640 935369792 :=
  covers_six 933272640 256 4096 precision445 (by decide) (by decide) pass445.down

private def precision446 : ℕ := 0x3332336433534255632355553323234425243533424425233235424333333252342322234435343333223222333334423433333342223313233332382243344455542322332351242232243334236242213442333234243324242433467223332333353423233533332333432533322332433234233422243435533323322432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass446 : PLift (vtest6 935369792 256 4096 precision446 = true) := ⟨by decide +kernel⟩
private theorem block446 : Covers 935369792 937466944 :=
  covers_six 935369792 256 4096 precision446 (by decide) (by decide) pass446.down

private def precision447 : ℕ := 0x4233432344334326245322345423252333333234436512223234252343521234344454335533242323454433343641324223242322323332234223442434342833333434243421424332232323222213321323362454433335323235332443325383443223214233223233552232422351232223132232322253522325253232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass447 : PLift (vtest6 937466944 256 4096 precision447 = true) := ⟨by decide +kernel⟩
private theorem block447 : Covers 937466944 939564096 :=
  covers_six 937466944 256 4096 precision447 (by decide) (by decide) pass447.down

private def precision448 : ℕ := 0x2224324423424432232223332244334422423333343225232253323443333424544233324364242223223353333332355333343254333342233443433228447243324142343332333333433233233233333233333323423333332432433242235142123343221314424332323232132342332324432332212334532343263452
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass448 : PLift (vtest6 939564096 256 4096 precision448 = true) := ⟨by decide +kernel⟩
private theorem block448 : Covers 939564096 941661248 :=
  covers_six 939564096 256 4096 precision448 (by decide) (by decide) pass448.down

private def precision449 : ℕ := 0x3534224243251362343244433323225513222233234533323353632323343222223244283335223324355342323323334332322352323322562324243332243234725325333423462235224434332233222352232243333342243433322442234224213374224325352336353233243244334432334732242223332376324362
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass449 : PLift (vtest6 941661248 256 4096 precision449 = true) := ⟨by decide +kernel⟩
private theorem block449 : Covers 941661248 943758400 :=
  covers_six 941661248 256 4096 precision449 (by decide) (by decide) pass449.down

private def precision450 : ℕ := 0x2334443332363542242332433253333177344324323342433433333456542322333422332323322623445343324213732233222333332224422333326323324432534424224325345233324543354323353243432235662625242242254342233332323333232423233343465333322462334733233323322262433334532232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass450 : PLift (vtest6 943758400 256 4096 precision450 = true) := ⟨by decide +kernel⟩
private theorem block450 : Covers 943758400 945855552 :=
  covers_six 943758400 256 4096 precision450 (by decide) (by decide) pass450.down

private def precision451 : ℕ := 0x2343332323246543424223243333522333343233332243234333143212234322236232453333224632233232534364133373314323244223334243342222534133342243234344233323654243224223333433223334233422232322532231332223434322542545442233363325452322333334355323333232324433222322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass451 : PLift (vtest6 945855552 256 4096 precision451 = true) := ⟨by decide +kernel⟩
private theorem block451 : Covers 945855552 947952704 :=
  covers_six 945855552 256 4096 precision451 (by decide) (by decide) pass451.down

private def precision452 : ℕ := 0x2233433324332263322344632322233242232245245432324246552333334343433233222222613453322342323343323334332463544223345332222335243434315243464232224524232243423332232222352363234323133334325353222523332223232535224233533277535442322546242335332434434344324232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass452 : PLift (vtest6 947952704 256 4096 precision452 = true) := ⟨by decide +kernel⟩
private theorem block452 : Covers 947952704 950049856 :=
  covers_six 947952704 256 4096 precision452 (by decide) (by decide) pass452.down

private def precision453 : ℕ := 0x2333222233233373222423222322232223422537323335343234321332332323552232242332323332322224334363332224351228333343244442232222433222334232235323214412245332523124332321543422324315444423342222423332433224322243344332732234334334343323422432433443214233472423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass453 : PLift (vtest6 950049856 256 4096 precision453 = true) := ⟨by decide +kernel⟩
private theorem block453 : Covers 950049856 952147008 :=
  covers_six 950049856 256 4096 precision453 (by decide) (by decide) pass453.down

private def precision454 : ℕ := 0x4234533332342322223222333354434426423422443433333232323332244224324353323334222452232423553413223434342233534312353334334333332244352334242232443233344223343321342334433524324413232232443342243313335234222242242422242433333322383424424334324454324333224446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass454 : PLift (vtest6 952147008 256 4096 precision454 = true) := ⟨by decide +kernel⟩
private theorem block454 : Covers 952147008 954244160 :=
  covers_six 952147008 256 4096 precision454 (by decide) (by decide) pass454.down

private def precision455 : ℕ := 0x2452424434233533233232732427223432364333313333335335462435223432434315223433223433332432235345324123524434243424542344543345224433323343224322244342424223334633422324523232632334331533324435223352235342344223243244433423423233431323323434323521331232322222
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass455 : PLift (vtest6 954244160 256 4096 precision455 = true) := ⟨by decide +kernel⟩
private theorem block455 : Covers 954244160 956341312 :=
  covers_six 954244160 256 4096 precision455 (by decide) (by decide) pass455.down

private def precision456 : ℕ := 0x3744535222243232433322234332432322332333329314323234432332242433323322333244343342232132645433322254324462243343124432322322434322226323322244233442334523233243342233425483432433433353452333344434233353333252353253322412533444226322233252233324264325234223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass456 : PLift (vtest6 956341312 256 4096 precision456 = true) := ⟨by decide +kernel⟩
private theorem block456 : Covers 956341312 958438464 :=
  covers_six 956341312 256 4096 precision456 (by decide) (by decide) pass456.down

private def precision457 : ℕ := 0x3423322324223232222333523623433345123624243413323233342223363232332242222213423323232624354533425222212423356223422223223443432444242524333233552333542462333432223223234244622323327333332331333343333444221333344238444425542423542314333223322223333424222233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass457 : PLift (vtest6 958438464 256 4096 precision457 = true) := ⟨by decide +kernel⟩
private theorem block457 : Covers 958438464 960535616 :=
  covers_six 958438464 256 4096 precision457 (by decide) (by decide) pass457.down

private def precision458 : ℕ := 0x4333122342253333334324223233354225364633332333343333322333235432244334223344223222423333342232423445422433542422322443322323335233533332333243223324243243433322323353342433374226433332223224322332443425233434223242233434342332343422363324232443342231345442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass458 : PLift (vtest6 960535616 256 4096 precision458 = true) := ⟨by decide +kernel⟩
private theorem block458 : Covers 960535616 962632768 :=
  covers_six 960535616 256 4096 precision458 (by decide) (by decide) pass458.down

private def precision459 : ℕ := 0x3435323234324342432343342253534222332322223343335342233233423463243232423424342423425324325332325324222342326235233332234233423353333322343453434552514233332245232352342343353424342134325242223346432244343322124332433133254247233332452342523234233323233323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass459 : PLift (vtest6 962632768 256 4096 precision459 = true) := ⟨by decide +kernel⟩
private theorem block459 : Covers 962632768 964729920 :=
  covers_six 962632768 256 4096 precision459 (by decide) (by decide) pass459.down

private def precision460 : ℕ := 0x3542224223223332354231342448324233252434412333324264233253523343326432332423433423343327324324434224232454322333342343322722323224232332324123333343222223722423443345443353345333341334434323344223323343532244223332334234233235462325452244444233223335233234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass460 : PLift (vtest6 964729920 256 4096 precision460 = true) := ⟨by decide +kernel⟩
private theorem block460 : Covers 964729920 966827072 :=
  covers_six 964729920 256 4096 precision460 (by decide) (by decide) pass460.down

private def precision461 : ℕ := 0x2332525323335334422215421724423322233333264335442373223332323432522335313532332345332243234232233224422333224453322223433335236424424232332223532443244522233332233432321531234335333225246334324432335333423234222543232333243214324232332242623453322365543223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass461 : PLift (vtest6 966827072 256 4096 precision461 = true) := ⟨by decide +kernel⟩
private theorem block461 : Covers 966827072 968924224 :=
  covers_six 966827072 256 4096 precision461 (by decide) (by decide) pass461.down

private def precision462 : ℕ := 0x2434332333324342333342333432342343233322322343333232334354222633334343244234432242243332222243232325323343242333233234233332332623232354622333322243533423252222223444232333224224333213332322334234332453343323245243423226243324433444522242224342322342342331
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass462 : PLift (vtest6 968924224 256 4096 precision462 = true) := ⟨by decide +kernel⟩
private theorem block462 : Covers 968924224 971021376 :=
  covers_six 968924224 256 4096 precision462 (by decide) (by decide) pass462.down

private def precision463 : ℕ := 0x2323234423434322222342322532222233342454142234425434342233334534223234422423423324212453532223535543533444534443243447352243434252442354234233342322263332233522422332233323334334333323334232332255244332322444332373333333332325522332232343332452233333231232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass463 : PLift (vtest6 971021376 256 4096 precision463 = true) := ⟨by decide +kernel⟩
private theorem block463 : Covers 971021376 973118528 :=
  covers_six 971021376 256 4096 precision463 (by decide) (by decide) pass463.down

private def precision464 : ℕ := 0x4223233325344254122342324332223422323235314322333222333243322522522244553234253223233241223322323483233553473334332234244331345534322342331232433233223222343323123433324236483333242522232332332335342465245343243431535432434343333222335333342222436343342342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass464 : PLift (vtest6 973118528 256 4096 precision464 = true) := ⟨by decide +kernel⟩
private theorem block464 : Covers 973118528 975215680 :=
  covers_six 973118528 256 4096 precision464 (by decide) (by decide) pass464.down

private def precision465 : ℕ := 0x3232422332433323233343242425232244434432424244426364433434434364226333333323342233242243224343225225332223241433333322243244334332323226424346233212536633433432436222314334424233224344446332323323322336232245222244323323343363333543222223423332435223232242
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass465 : PLift (vtest6 975215680 256 4096 precision465 = true) := ⟨by decide +kernel⟩
private theorem block465 : Covers 975215680 977312832 :=
  covers_six 975215680 256 4096 precision465 (by decide) (by decide) pass465.down

private def precision466 : ℕ := 0x3234334235332222422333352351243323343433245232435433222232434253433423322323432344442333623233573441232435333353332463632253354333224322534233242432363233333333233353434225322413433222335434324483223232434233246433233323443733342432343423342432423422321423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass466 : PLift (vtest6 977312832 256 4096 precision466 = true) := ⟨by decide +kernel⟩
private theorem block466 : Covers 977312832 979409984 :=
  covers_six 977312832 256 4096 precision466 (by decide) (by decide) pass466.down

private def precision467 : ℕ := 0x6245432232333234322214223432232323314433242434343433242633223224332232246323232433352432344224334542243453443234322345432222433433423352342324233423322244333232422272523222232243133333224372343433344422424343432433334223332334334222443355252323223535653424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass467 : PLift (vtest6 979409984 256 4096 precision467 = true) := ⟨by decide +kernel⟩
private theorem block467 : Covers 979409984 981507136 :=
  covers_six 979409984 256 4096 precision467 (by decide) (by decide) pass467.down

private def precision468 : ℕ := 0x3324323353342222433334222232344323324343333343243236342233353212423222222732225343433323232343232243133433233333434354524224223313225222233433232343332422343424233334344244223232242343433332433622333434532213244233422333322433244325534364423213332334222352
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass468 : PLift (vtest6 981507136 256 4096 precision468 = true) := ⟨by decide +kernel⟩
private theorem block468 : Covers 981507136 983604288 :=
  covers_six 981507136 256 4096 precision468 (by decide) (by decide) pass468.down

private def precision469 : ℕ := 0x3234233452532432233322322533542223322233334424412533332423323222533333423234242333453333241333335432324243234344342231444325343333325342483724433532422423532223344322423233534222351323323431433232243342433223434333375233322354332233427237533433432452333226
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass469 : PLift (vtest6 983604288 256 4096 precision469 = true) := ⟨by decide +kernel⟩
private theorem block469 : Covers 983604288 985701440 :=
  covers_six 983604288 256 4096 precision469 (by decide) (by decide) pass469.down

private def precision470 : ℕ := 0x4233233244231232233442443423433222364324332223221333425332333443343322132333324412333443223332232232242124334332234353326332242246133333533322532312233443433224322332232344324324244234433333632535322423233232323332432442334332332225443422422224322223333533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass470 : PLift (vtest6 985701440 256 4096 precision470 = true) := ⟨by decide +kernel⟩
private theorem block470 : Covers 985701440 987798592 :=
  covers_six 985701440 256 4096 precision470 (by decide) (by decide) pass470.down

private def precision471 : ℕ := 0x2433234333422437334233432422434424242323333332444252233324225433322223423234233233344353223253232434352234331323133333352223325322342243333342333224143232322332343322344232224333224253313523342534253316313253323432233325333423223224363454222344255223323323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass471 : PLift (vtest6 987798592 256 4096 precision471 = true) := ⟨by decide +kernel⟩
private theorem block471 : Covers 987798592 989895744 :=
  covers_six 987798592 256 4096 precision471 (by decide) (by decide) pass471.down

private def precision472 : ℕ := 0x5231345322334455322432234323342325243322332423453333222333334253332225232221422533352225332444453332423322232333266443433344254453223343463413323463533252222432224324323312532233252233343322433322323235632344243232234353233372334524334337364422234454212325
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass472 : PLift (vtest6 989895744 256 4096 precision472 = true) := ⟨by decide +kernel⟩
private theorem block472 : Covers 989895744 991992896 :=
  covers_six 989895744 256 4096 precision472 (by decide) (by decide) pass472.down

private def precision473 : ℕ := 0x3232233353443722326323343245173222433323534332133244523342333453231232423333323431322533223423433243235323433332247322122231232352425232232223353323633222242333312234263243432322523444332233252234313332443424243224633443445434352223332323222332332324334322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass473 : PLift (vtest6 991992896 256 4096 precision473 = true) := ⟨by decide +kernel⟩
private theorem block473 : Covers 991992896 994090048 :=
  covers_six 991992896 256 4096 precision473 (by decide) (by decide) pass473.down

private def precision474 : ℕ := 0x4223534232413323243433431544353334323347243432336334336243225332525322423353233423332223233433533733533334343322352322233323332333323244322342323422233234234523333333232434433333223423333234243323353554232332242343334253333233334233424463243342242323232232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass474 : PLift (vtest6 994090048 256 4096 precision474 = true) := ⟨by decide +kernel⟩
private theorem block474 : Covers 994090048 996187200 :=
  covers_six 994090048 256 4096 precision474 (by decide) (by decide) pass474.down

private def precision475 : ℕ := 0x3242423333233344346433364332423532333324322332433432444333522433724222334232123222211232457456322333224243222324421223344322735623353344343335432223333433333522433332335244222267333533322423634333232332524453323233222233333333333333443221531223344334344333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass475 : PLift (vtest6 996187200 256 4096 precision475 = true) := ⟨by decide +kernel⟩
private theorem block475 : Covers 996187200 998284352 :=
  covers_six 996187200 256 4096 precision475 (by decide) (by decide) pass475.down

private def precision476 : ℕ := 0x43333333313534233333632733243222423233223335323122224262223431325453323526242243325323323442423553544323223233443223333532362234223245332342525222323322442423322232333435235332235452323323222373473535434234343322232434323333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def pass476 : PLift (vtest6 998284352 224 4096 precision476 = true) := ⟨by decide +kernel⟩
private theorem block476 : Covers 998284352 1000119360 :=
  covers_six 998284352 224 4096 precision476 (by decide) (by decide) pass476.down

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

end SixDigits

theorem OMA.solution : OMA.R_oeis_a131616_R1.H1 := by
  intro k lo hi
  exact SixDigits.cover40000to1000119360 k lo (by omega)
