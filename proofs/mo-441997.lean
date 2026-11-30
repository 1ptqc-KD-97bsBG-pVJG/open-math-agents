import OMAStatements.S_mo_441997
import Mathlib

namespace OMA.P_mo_441997

lemma relIndex_sup_normal {G : Type} [Group G] [Finite G] (M Q : Subgroup G) [Q.Normal] :
    M.relIndex (M ⊔ Q) = M.relIndex Q := by
  have h1 := Subgroup.relIndex_mul_relIndex (M ⊓ Q) M (M ⊔ Q) inf_le_left le_sup_left
  have h2 := Subgroup.relIndex_mul_relIndex (M ⊓ Q) Q (M ⊔ Q) inf_le_right le_sup_right
  rw [Subgroup.relIndex_sup_right, Subgroup.inf_relIndex_right] at h2
  have h3 : (M ⊓ Q).relIndex M = Q.relIndex M := by
    rw [inf_comm, Subgroup.inf_relIndex_right]
  rw [h3] at h1
  have hpos : 0 < Q.relIndex M :=
    Nat.pos_of_dvd_of_pos (Subgroup.relIndex_dvd_card Q M) Nat.card_pos
  rw [← h2] at h1
  rw [mul_comm (M.relIndex Q)] at h1
  exact Nat.eq_of_mul_eq_mul_left hpos h1

lemma comm_quot {G : Type} [Group G] (Q P R : Subgroup G) [Q.Normal]
    (hP : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x)
    (hR : ∀ x ∈ R, ∀ y ∈ R, x * y = y * x)
    (hPR : ∀ x ∈ P, ∀ r ∈ R, x * r = r * x)
    (htop : Q ⊔ (P ⊔ R) = ⊤) (a b : G) :
    Commute (QuotientGroup.mk' Q a) (QuotientGroup.mk' Q b) := by
  let f := QuotientGroup.mk' Q
  let T : Set G := (P : Set G) ∪ (R : Set G)
  -- The projection kills Q, so the images of P and R generate the quotient.
  have hclosure : Subgroup.closure (f '' T) = ⊤ := by
    have hmap := congrArg (Subgroup.map (QuotientGroup.mk' Q)) htop
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective Q)] at hmap
    rw [← MonoidHom.map_closure, show Subgroup.closure T = P ⊔ R by
      simp [T, Subgroup.closure_union, Subgroup.closure_eq]]
    exact hmap
  have : IsMulCommutative (Subgroup.closure (f '' T)) :=
    Subgroup.isMulCommutative_closure (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← map_mul, ← map_mul]
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hP x hx y hy]
      · rw [hPR x hx y hy]
      · rw [hPR y hy x hx]
      · rw [hR x hx y hy])
  have mem (x : G) : f x ∈ Subgroup.closure (f '' T) := by
    rw [hclosure]
    exact Subgroup.mem_top _
  exact congrArg Subtype.val (mul_comm' ⟨f a, mem a⟩ ⟨f b, mem b⟩)

end OMA.P_mo_441997

theorem OMA.solution : type_of% @OMA.S_mo_441997.main := by
  intro G _ _ p q _ _ hpq _ _ _ P Q R hPcyc hQn _ _ hRcard _ htop hPR _ M₁ hlt hmax hdvd
  have hQM : (Q : Subgroup G) ≤ M₁ := by
    by_contra hn
    have hlt2 : M₁ < M₁ ⊔ (Q : Subgroup G) :=
      lt_of_le_of_ne le_sup_left (fun e => hn (e ▸ le_sup_right))
    have heq := hmax _ hlt2 (sup_le hlt.le le_sup_right)
    rw [← heq, OMA.P_mo_441997.relIndex_sup_normal] at hdvd
    have hd2 := dvd_trans hdvd (Subgroup.relIndex_dvd_card M₁ (Q : Subgroup G))
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup'
    rw [hk] at hd2
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)).mp
      ((Fact.out : p.Prime).dvd_of_dvd_pow hd2)
    exact hpq this
  have hPc : ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G), x * y = y * x := by
    intro x hx y hy
    have := (IsCyclic.commGroup (α := (P : Subgroup G))).mul_comm ⟨x, hx⟩ ⟨y, hy⟩
    simpa using congrArg Subtype.val this
  have hRc : ∀ x ∈ (R : Subgroup G), ∀ y ∈ (R : Subgroup G), x * y = y * x := by
    intro x hx y hy
    have hcyc : IsCyclic (R : Subgroup G) := isCyclic_of_prime_card (p := 2) hRcard
    have := (IsCyclic.commGroup (α := (R : Subgroup G))).mul_comm ⟨x, hx⟩ ⟨y, hy⟩
    simpa using congrArg Subtype.val this
  refine ⟨fun n hn g => ?_⟩
  have hc := OMA.P_mo_441997.comm_quot (Q : Subgroup G) P R hPc hRc hPR htop g n
  have hmem : g * n * g⁻¹ * n⁻¹ ∈ (Q : Subgroup G) := by
    rw [← QuotientGroup.eq_one_iff]
    have e : ((g * n * g⁻¹ * n⁻¹ : G) : G ⧸ (Q : Subgroup G)) =
        QuotientGroup.mk' (Q : Subgroup G) g * QuotientGroup.mk' (Q : Subgroup G) n *
        (QuotientGroup.mk' (Q : Subgroup G) g)⁻¹ * (QuotientGroup.mk' (Q : Subgroup G) n)⁻¹ := by
      simp
    rw [e, hc.eq]; group
  have : g * n * g⁻¹ = (g * n * g⁻¹ * n⁻¹) * n := by group
  rw [this]
  exact M₁.mul_mem (hQM hmem) hn
