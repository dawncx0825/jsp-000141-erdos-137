import ScalarFrameEndPrefix
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ α β : Type} [Field K] [NumberField K] {G n b : ℕ} {J : Sector}
    {v : FinPlace K} {κ : ℝ} {top ε : ℝ}


namespace Plan
variable (L : Plan K σ G n b top) (k : Λ → ℕ) (base : History G σ → ℝ)
    [Profiles] [NeZero b] [NeZero n] (W : WindowPrice.System K)
    (C : Menu K α β σ G n) (a : History G σ)

theorem scale_pos : 0 < scale G n b L.ω := by
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos b))
    (Nat.cast_pos.mpr Fintype.card_pos)) L.pos

set_option maxHeartbeats 1200000 in
omit [NeZero b] [NeZero n] in
theorem low_price (mass : L.J.mass = L.ω) (ht : 0 ≤ top)
    (hm : ∀ i, 0 ≤ (L.tape a).top i) (l : Λ) (hk : 0 < k l) :
    W.C.cost ((L.family k base a).T l) ≤ (L.snapshot a).base + (L.tape a).allowance L.F L.p +
      scale G n b L.ω * (top * Packets.prefixRate K (k l)) := by
  refine cold_ub W fun M => ?_
  have hp := prefix_cost (L.snapshot a) M L.c L.hc hk ht
  rw [mass] at hp
  have hu := ((L.tape a).low_bound L.F L.hs M hm).sup hp
  rw [← map_add] at hu
  change (((L.snapshot a).marker + outputs (modrow L.c L.hc (k l) top)
    (L.snapshot a).typed).read M).UB _ _
  rw [Test.read_add]
  exact hu.mono le_rfl (sup_le le_rfl le_rfl)

set_option maxHeartbeats 1500000 in
omit [NeZero b] [NeZero n] in
theorem high_price {E : ℝ} (ht : 0 ≤ top) (hm : ∀ i, top ≤ (L.tape a).top i)
    (he : ∀ M : ScaledModel W.v₀ 0, ((L.tape a).leaves M top).UB ⊥
      (Asymptotic.const M.U (top*E))) :
    W.C.cost (L.marker k base a + (L.family k base a).modular top 0) ≤
      (L.snapshot a).base + (L.tape a).allowance L.F L.p +
        top * (E - (L.tape a).length) := by
  unfold family
  rw [zero_output]
  refine cold_ub W fun M => ?_
  exact (L.tape a).high_bound L.F L.hs M ht hm (he M) L.hu
    (modrow L.c L.hc 0 top) (fun _ => le_rfl)

set_option maxHeartbeats 1800000 in
theorem upper_raw {ρ E : ℝ} (mass : L.J.mass = L.ω) (ht : 0 ≤ top)
    (hm : ∀ i, top ≤ (L.tape a).top i) (hk : ∀ l, 0 < k l)
    (he : ∀ M : ScaledModel W.v₀ 0, ((L.tape a).leaves M top).UB ⊥
      (Asymptotic.const M.U (top*E)))
    (hc : (L.tape a).allowance L.F L.p ≤ ρ * scale G n b L.ω)
    (hl : ρ ≤ base a + ε)
    (hw : top * (E - (L.tape a).length) ≤
      (top * C.slope 1 + (base a + ε - ρ)) * scale G n b L.ω) :
    L.Upper k base W C ε a := by
  have hd := L.scale_pos
  constructor
  · intro l
    have hu := L.low_price k base W a mass ht (fun i => ht.trans (hm i)) l (hk l)
    rw [div_le_iff₀ hd,add_mul,add_mul,add_mul,div_mul_cancel₀ _ hd.ne']
    linarith only [hu,hc,mul_le_mul_of_nonneg_right hl hd.le]
  have hu := L.high_price k base W a ht hm he
  rw [div_le_iff₀ hd,add_mul,add_mul,add_mul,div_mul_cancel₀ _ hd.ne']
  linarith only [hu,hc,hw]

end Plan
end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms Plan.low_price
#print axioms Plan.high_price
#print axioms Plan.upper_raw
