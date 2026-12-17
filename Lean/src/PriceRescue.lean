import PriceFixed
import PriceBalance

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
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  (V : α → Actual E) (r : ℕ) (X t : ℝ)
  (F : α → Form (b.alphabet E) β) (d : Branch E r → γ → ℕ)

include hm hg hu in
theorem rescue {D : Band} {U H : ℝ} {e l : ℕ} (n : ℕ) (hn : n ≠ 0)
    (hU : 0 ≤ U) (hH : U ≤ H) (hs : r ≤ b.shifts) (hD : D.hi ≤ v.resPrime.val * D.lo)
    (hr : Function.Surjective (AddMonoidHom.pi (fun i => (F i).toAddMonoidHom)))
    (hj : ∀ i j, 2*marks v r X t (V i) j ≤ b.n) (hb : D.hi * H ≤ b.energy)
    (hch : ∀ i, chargeAt hζ X (V i) v r t ≤ D.lo * U)
    (hgap : ∀ i j, marks v r X t (V i) j * (natDepth v.resPrime n /
      (v.resPrime.val:ℝ)^j.1.val) ≤ D.lo * (H-U))
    (hl : ∀ j ≤ r, D.hi * U ≤ e * threshold v.resPrime j)
    (he : ∀ i j, e*marks v r X t (V i) j ≤ l) (hd : l ≤ b.n)
    (A O : BProbe L I (fun _ => β → b.alphabet E))
    (τ : γ → ℝ) (c : ℝ)
    (hmass : ∀ j, (∑ i, (marks v r X t (V i) j:ℝ)) = ∑ i, (d j i:ℝ))
    (hfee : (actualRegister v T I V r X t F D U).defect (O ⊔ A) ≤
      (∑ j, rowFee (d j) τ D U) + D.width*c) :
    let J := actualRegister v T I V r X t F D
    ∃ Q : BProbe L I (fun _ => β → ModO E (v.resPrime.val ^ l)), Q.Ceil U ∧
      Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤ (J H).pull (scaleTuple n) ∧
      Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤ A ∧
      returnMass r d D τ - D.width * (c + ∑ i, chargeAt hζ X (V i) v r t) -
        O.defect A ≤ Q.cap := by
  intro J
  obtain ⟨Q,hQ,hJ,hA,hcap⟩ := fixed_register v T I V r X t F n hn hU hH hs hj hb hgap hl he hd A
  refine ⟨Q,hQ,hJ,hA,?_⟩
  have h₁ := Strip.rect_flat hU ((mul_le_mul_of_nonneg_left hH D.hi_pos.le).trans hb)
  have high (i) : (Strip.rect b D U).High D (chargeAt hζ X (V i) v r t) := by
    refine ⟨h₁.onBand,fun a h => ?_⟩
    rw [h₁.of_mem h]
    exact (hch i).trans (mul_le_mul_of_nonneg_right h.1 hU)
  have hc : (J U).cap = totalMarked v r X t V * (D.len * U) -
      D.width * ∑ i, chargeAt hζ X (V i) v r t := by
    unfold J actualRegister
    rw [cap_pull _ _ (.of_forall fun _ => hr),
      register_cap hζ hm hg hu v T I _ V r X t hs (h₁.onBand.simple hD) hj high,h₁.area]
  have h₂ : (O ⊔ A).defect A = O.defect A := by simp only [defect,sup_assoc,sup_idem]
  have h₃ := (defect_triangle (J U) (O ⊔ A) A).trans (add_le_add hfee h₂.le)
  change Q.cap = (J U).cap - (J U).defect A at hcap
  rw [hcap,hc,← mass_net v V r X t d D τ U hmass]
  exact le_trans (le_of_eq (by ring)) (sub_le_sub_left h₃ _)

end
end Erdos137.Price
#print axioms Erdos137.Price.rescue
