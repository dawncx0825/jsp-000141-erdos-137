import PriceScalarTap
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Frame L P b) (I : Sector)
  {α β : Type} [Fintype α] [Fintype β]
  (V : α → Actual E) (r : ℕ) (X t : ℝ)
  (F : α → Form (b.alphabet E) β) (D : Band) (τ : α → ℝ)

def scalarMass (d : α → ℝ) := ∑ i, (∑ j, (marks v r X t (V i) j:ℝ))*d i

include hm hg hu in
theorem scalar_credit (hs : r ≤ b.shifts)
    (hj : ∀ i j, 2*marks v r X t (V i) j ≤ b.n)
    (hb : ∀ i, D.hi * τ i ≤ b.energy) (d : α → ℝ)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ τ i)
    (hch : ∀ i, chargeAt hζ X (V i) v r t ≤ D.lo * (τ i - d i))
    (A : BProbe L I (fun _ => β → b.alphabet E))
    (hA : ∀ i, readsAt I A (d i) (F i)) :
    (exitRegister v T I V r X t F D τ).defect A ≤
      returnMass r (fun j i => marks v r X t (V i) j) D τ -
        D.width * ((∑ i, chargeAt hζ X (V i) v r t) + D.lo * scalarMass v V r X t d) := by
  unfold exitRegister
  rw [returnMass,sum_comm,scalarMass,mul_sum,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  refine (defect_mono le_rfl (Finset.sup_const_le (s:=(univ : Finset α)) (a:=A))).trans ?_
  refine (defect_finset_sup _ _ _).trans (sum_le_sum fun i _ => ?_)
  let g := Strip.rect b D (d i)
  have hh : g.Flat D (d i) := Strip.rect_flat (hd i).1
    ((mul_le_mul_of_nonneg_left (hd i).2 D.hi_pos.le).trans (hb i))
  have he : (T.F I g).pull (literalRow T (F i).toAddMonoidHom) ≤ A := by
    refine (pull_pull (T.F I g) T.lit (fun _ => (F i).toAddMonoidHom)).symm.trans_le ?_
    exact (pull_mono _ ((le_tap (hd i).1).mpr ((T.ceil_F I _ hh.ceil).pull (hd i).1 _))).trans (hA i)
  refine (defect_mono le_rfl he).trans ((defect_pull_le ..).trans ?_)
  rw [← sum_mul,mul_left_comm D.lo]
  exact scalar_strip hζ hm hg hu v T I V r X t D τ i hs (hj i) (hb i)
    (hd i).1 (hd i).2 (hch i)

end
end Erdos137.Price
#print axioms Erdos137.Price.scalar_credit
