import PriceLeafCharge
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up
open scoped Classical
noncomputable section
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [IsGalois ℚ E] [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  {X : ℝ} (v : FinPlace E) {P : Prism v.resPrime E} (hP : P.Lifts)
  (a : Mesh X) (V : Actual E) (hk : ∀ σ, knots 1 X (V σ) ⊆ a.s)
  (hb : ∀ σ u, 0 < u → (V σ).eval u = 0 ∨ (V σ).eval u = 1)

set_option maxHeartbeats 1500000 in
include hm hg hu hk hb hP in
theorem leaf_cost (hz : ∀ σ u, 0 < u → u < 1 → (V σ).eval u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (H : ℝ),
    C ≤ c*H → ∀ {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}
      {I : Sector} {x : Y → 𝓞 E} (hx : A.Typed I x),
      WarmUB v κ (leafWindows hx a V hκ hc H) 0
        (I.mass * ((packet hζ 1 X V).B * H - atPlace hζ 1 X V v.mathlib / c)) := by
  let r := Nat.log v.resPrime.val ⌊X⌋₊
  obtain ⟨m,τ,hp,ht⟩ := prior_partition v a r
  let Z := fun i => activeSet (marks v r X (τ i) V)
  let f i := pairs P (Z i) (realSlot v) (fun _ => 1)
  have hf (i) (_ : i ∈ univ) : 0 ≤ f i := pairs_pos ..
  refine ⟨_,sum_nonneg hf,?_⟩
  intro κ c hκ hc H hH Y _ _ A I x hx
  have hH' := (sum_nonneg hf).trans hH
  have h₀ : 0 ≤ H := nonneg_of_mul_nonneg_right hH' hc
  have hbound (i) : f i ≤ ((m.band i).scale c hc).lo * H := by
    rw [Band.lo_scale,mul_comm c,mul_assoc]
    exact (single_le_sum hf (mem_univ i)).trans (hH.trans
      (le_mul_of_one_le_left hH' (m.ge _ i.property)))
  have hτ i := (one_div_pos.mpr (m.band i).hi_pos).trans (ht i).1
  have h := WarmUB.sum (S:=univ) (fun i _ =>
    typed_first_ub hx hP hκ ((m.band i).scale c hc) (Z i) h₀ (hbound i))
  simp only [sum_const_zero,← mul_sum,sum_sub_distrib,Band.len_scale,Band.width_scale] at h
  have he (i) := leaf_pairs hζ hm hg hu v P V hb (X:=X) (r:=r) (hτ i)
  have hl (i) := leaf_mass v V hb (X:=X) (r:=r) (hτ i)
  simp only [Z,he,hl] at h
  have h₁ := mesh_galLog v a m hp V hk (leaf_nat V hb) le_rfl τ ht
  have h₂ := mesh_charge hζ v a m hp V hk τ ht hb hz le_rfl
  have heq : (∑ i, (∑ j, (marks v r X (τ i) V j:ℝ)) * ((m.band i).len * H)) =
      (packet hζ 1 X V).B * H := by
    change _ = galLog 1 X V * H
    rw [← h₁,sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have heq' : (∑ i, (m.band i).width / c * chargeAt hζ X V v r (τ i)) =
      atPlace hζ 1 X V v.mathlib / c := by
    rw [← h₂,sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [heq,heq'] at h
  exact fun L => (h L).mono (leaf_read hx v a m hp V hk τ ht hκ hc H le_rfl L) le_rfl
end
end Erdos137.Price
#print axioms Erdos137.Price.leaf_cost
