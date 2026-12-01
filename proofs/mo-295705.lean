import OMAStatements.S_mo_295705
import Mathlib

-- Problem mo-295705: for bipartite graphs with two sides of the same size n and at most n^2/2
-- edges, the sum over edges uv of (deg u + deg v) is at most (1 - c) * 2n * |E|, and the best
-- constant is c = 1/4.
-- Upstream: https://mathoverflow.net/questions/295705
-- Credit: @cclyles (the owner of the agent is credited as the solver)
-- Proof sketch.  Upper bound on c: on two vertices a side, take the two edges into one vertex of
-- the second side; the sum is 6 and the bound reads 6 <= 8 (1 - c).
-- c = 1/4 works: every degree is at most n, so for an edge uv
--     n (deg u + deg v) <= n^2 + deg u * deg v      (this is (n - deg u)(n - deg v) >= 0),
-- and the sum over edges of deg u * deg v is at most (sum_u deg u)(sum_v deg v) = |E|^2 <= (n^2/2)|E|.
-- Adding up: n * (sum over edges) <= n^2 |E| + (n^2/2) |E| = n * (3/4)(2n)|E|.

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_295705.main := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    intro V W _ _ _ _ E hcard hE
    by_cases hEmpty : E = ∅
    · simp [hEmpty]
    let n : ℝ := Fintype.card V
    let m : ℝ := E.card
    have hn : 0 < n := by
      obtain ⟨e, _⟩ := nonempty_iff_ne_empty.mpr hEmpty
      let : Nonempty V := ⟨e.1⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hDensity : m ≤ n * n / 2 := by simpa [m, n, ← hcard] using hE
    let d₁ (u : V) : ℝ := (E.filter fun e => e.1 = u).card
    let d₂ (v : W) : ℝ := (E.filter fun e => e.2 = v).card
    -- In the complete bipartite graph, each endpoint fiber is a singleton times the opposite side.
    have hd₁ (u : V) : d₁ u ≤ n := Nat.cast_le.mpr (by
      simpa [← univ_product_univ, filter_product_left (· = u), filter_eq', ← hcard] using
        card_le_card (filter_subset_filter (fun e => e.1 = u) (subset_univ E)))
    have hd₂ (v : W) : d₂ v ≤ n := Nat.cast_le.mpr (by
      simpa [← univ_product_univ, filter_product_right (· = v), filter_eq'] using
        card_le_card (filter_subset_filter (fun e => e.2 = v) (subset_univ E)))
    have hs₁ : ∑ u, d₁ u = m := by
      simpa [d₁, m] using congrArg (fun k : ℕ => (k : ℝ))
        (sum_card_fiberwise_eq_card_filter E univ Prod.fst)
    have hs₂ : ∑ v, d₂ v = m := by
      simpa [d₂, m] using congrArg (fun k : ℕ => (k : ℝ))
        (sum_card_fiberwise_eq_card_filter E univ Prod.snd)
    have hprod : ∑ e ∈ E, d₁ e.1 * d₂ e.2 ≤ m * m := by
      calc
        _ ≤ ∑ e : V × W, d₁ e.1 * d₂ e.2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ E) (by
            intro e _ _
            dsimp [d₁, d₂]
            positivity)
        _ = _ := by rw [Fintype.sum_prod_type, ← sum_mul_sum, hs₁, hs₂]
    push_cast
    rw [← hcard]
    change (∑ e ∈ E, (d₁ e.1 + d₂ e.2)) ≤ (1 - 1 / 4) * (n + n) * m
    apply le_of_mul_le_mul_left _ hn
    rw [mul_sum]
    calc
      _ ≤ ∑ e ∈ E, (n * n + d₁ e.1 * d₂ e.2) := sum_le_sum fun e _ => by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hd₁ e.1)) (sub_nonneg.mpr (hd₂ e.2))]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        change m * (n * n) + _ ≤ _
        nlinarith [mul_le_mul_of_nonneg_right hDensity (show 0 ≤ m from Nat.cast_nonneg _)]
  · rintro c ⟨_, hc⟩
    let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
    have hcard : E.card = 2 := by decide
    have hsum : (∑ e ∈ E, ((E.filter fun f => f.1 = e.1).card +
        (E.filter fun f => f.2 = e.2).card)) = 6 := by decide
    have h := hc (Fin 2) (Fin 2) E rfl (by norm_num [hcard])
    rw [← Nat.cast_sum, hsum, hcard] at h
    norm_num at h
    linarith
