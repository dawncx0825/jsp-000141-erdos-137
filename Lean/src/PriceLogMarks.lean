import PriceLogMesh
namespace Erdos137.Price
open NumberField Finset MeasureTheory Erdos137.Shift Pair Erdos137.Up Real
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : ℝ} (v : FinPlace E)
  (a : Mesh X) (m : Mesh v.resPrime.val) {r : ℕ}

theorem mesh_galLog
    (hm : ∀ x ∈ anchors a r v.resPrime.val, 1 ≤ x → x < v.resPrime.val → x ∈ m.s)
    (V : Actual E) (hk : ∀ σ, knots 1 X (V σ) ⊆ a.s)
    (hn : ∀ σ u, 0 < u → (cutVal X σ u V : ℝ) = observe X V σ u)
    (hd : Nat.log v.resPrime.val ⌊X⌋₊ ≤ r)
    (τ : ↥m.s → ℝ) (ht : ∀ l, τ l ∈ Set.Ioo (1/(m.band l).hi) (1/(m.band l).lo)) :
    (∑ l : ↥m.s, (m.band l).len * ∑ j, (marks v r X (τ l) V j:ℝ)) =
      galLog 1 X V := by
  have hp : (1:ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.prop.one_lt.le
  have hp' := zero_lt_one.trans_le hp
  have hx : 1 ≤ X := (a.lt _ a.start).le.trans (a.top _ a.start)
  have hi : X ≤ (v.resPrime.val:ℝ)^(r+1) :=
    (ramDepth_lt v.resPrime.prop X).le.trans (pow_le_pow_right₀ hp (Nat.succ_le_succ hd))
  have he (l : ↥m.s) (j : Fin (r+1)) (σ : Gal(E/ℚ)) :
      (marks v r X (τ l) V (j,σ):ℝ) = observe X V σ ((v.resPrime.val:ℝ)^j.val/τ l) :=
    hn _ _ (div_pos (pow_pos hp' _) ((one_div_pos.mpr (m.band l).hi_pos).trans (ht l).1))
  simp only [Fintype.sum_prod_type,he,mul_sum,galLog]
  rw [sum_comm]
  simp_rw [← fun σ => log_tower V σ hp hx r hi,
    fun σ => mesh_obs a m hp hm V σ (hk σ) τ ht]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (σ : Gal(E/ℚ)) (j : Fin (r+1)) => ∑ l : ↥m.s,
    (m.band l).len * observe X V σ ((v.resPrime.val:ℝ)^j.val/τ l))]
  exact sum_congr rfl fun j _ => sum_comm
end
end Erdos137.Price
#print axioms Erdos137.Price.mesh_galLog
