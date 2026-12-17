import PriceOverlap

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

theorem pull_slice (F : BProbe L I X) (Q : BProbe L I Y) (f : ∀ i, Y i →+ X i)
    (h : Q ≤ F.pull f) :
    ∃ B : BProbe L I X, B ≤ F ∧ B.pull f = Q ∧ B.cap = F.cap - (F.pull f).cap + Q.cap := by
  let G := F.raw.transfer f Q.raw
  have hG : G ≤ F.raw := Probe.transfer_le f F.raw Q.raw
  have hG' : Probe.tap 0 ≤ G := by
    refine (Probe.le_transfer_iff f F.raw (Probe.tap 0) Q.floor).mpr ⟨F.floor,?_⟩
    rw [Probe.pull_tap]
    exact Q.floor
  let B : BProbe L I X := ⟨G,hG',bd_of_le (P:=F) hG⟩
  have he : B.pull f = Q := by
    apply raw_injective
    change G.pull 0 f = Q.raw
    rw [show G = F.raw.transfer f Q.raw from rfl,Probe.pull_transfer _ _ Q.floor]
    exact inf_eq_left.mpr h
  refine ⟨B,hG,he,?_⟩
  have e : B.cap = F.cap - (F.pull f).defect Q := by
    apply scale_inj u I
    rw [map_sub,scale_cap,scale_cap,scale_defect]
    exact Probe.len_transfer f F.raw Q.floor
  rw [e,defect_of_ge h]
  ring

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g f h : Strip b} {D : Band}
  {a c : P.R}

theorem jet_preimage (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (hm : 0 < j)
    (hc : P.ev s c ≠ 0) (hh : h.High D (j * P.w s c)) (hf : f ≤ h.tilt (j * P.w s c)) :
    ∃ B : BProbe L I T.X, B ≤ T.jet I s j h ∧ T.C.star c B = T.jet I s j f ∧
      B.cap = j*f.area + D.width*(j * P.w s c) := by
  have hz := (T.jet_mono I s j hf).trans (jet_tilt_le T I hs hj hm hc h)
  obtain ⟨B,hB,he,hcap⟩ := pull_slice _ _ (T.C.act c) hz
  refine ⟨B,hB,he,?_⟩
  rw [hcap,← Coeff.star,jet_high_cap T I hs hj hm hc hh,jet_cap T I hs hj,jet_cap T I hs hj]
  ring

theorem delayed_pivot (r z w e : ∀ i, Y i →+ T.X i) (A : BProbe L I Y)
    (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (hm : 0 < j)
    (ha : P.ev s a ≠ 0) (hc : P.ev s c ≠ 0)
    (hg : g.On D) (hh : h.High D (j * P.w s c)) (hle : h ≤ g)
    (hf : f ≤ h.tilt (j * P.w s c))
    (hz : (T.jet I s j f).pull z ≤ A) (hw : (T.jet I s j h).pull w ≤ A)
    (he : (T.jet I s j g).pull e ≤ A)
    (heq : ∀ᶠ i in u, ∀ x, T.C.rep a i * r i x = T.C.rep c i * z i x + w i x + e i x) :
    ((T.jet I s j g).pull r).defect A ≤
      j * (g.area - f.area) + D.width * (j * (P.w s a - P.w s c)) := by
  let Q := T.jet I s j g
  obtain ⟨B,hB,hcz,hcost⟩ := jet_preimage T I hs hj hm hc hh hf
  have hB' : B ≤ Q := hB.trans (T.jet_mono I s j hle)
  let k := fun i => (T.C.act c i).comp (z i)
  have h₁ : (Q.pull r).defect ((T.C.star a Q).pull r) ≤ D.width * (j * P.w s a) := by
    refine (defect_pull_le ..).trans ?_
    rw [defect_of_ge (T.C.star_le (T.stable_jet I s j g) a)]
    exact jet_loss_le T I hs hj ha hg
  have h₂ : B.pull (k+w) ≤ A := by
    refine (pull_add_le B k w).trans (sup_le ?_ ((pull_mono _ hB).trans hw))
    unfold k
    rw [← pull_pull,← Coeff.star,hcz]
    exact hz
  have h₃ : (T.C.star a Q).pull r ≤ Q.pull (k+w) ⊔ A := by
    rw [Coeff.star,pull_pull]
    refine (pull_congr _ (g:=k+w+e) heq).trans_le
      ((pull_add_le Q (k+w) e).trans (sup_le_sup le_rfl he))
  have h₄ : ((T.C.star a Q).pull r).defect A ≤ Q.cap - B.cap := by
    refine (defect_mono h₃ (le_refl A)).trans ?_
    rw [defect,sup_assoc,sup_idem,← defect]
    exact (defect_mono le_rfl h₂).trans ((defect_pull_le ..).trans_eq (defect_of_ge hB'))
  refine (defect_triangle _ _ _).trans ((add_le_add h₁ h₄).trans_eq ?_)
  unfold Q
  rw [hcost,jet_cap T I hs hj]
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.delayed_pivot
