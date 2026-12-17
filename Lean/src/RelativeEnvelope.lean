/-
Adapted from OpenAI math d8a83e95,
OAI/NumberTheory/Beal/Jets/Prism.lean and JetBounds/Envelope.lean,
Apache License 2.0. Restrict to one fiber of the base-field embeddings.
-/
import RelativeBlock
import RelativeDoubled
import OAI.NumberTheory.Beal.JetBounds.Aligned

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open NumberField Finset Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {b : Budget p}
  {Q : Prism p E} (T : Frame L Q b) (I : Sector)
  {a d c : Q.R} {m : ℕ} {s : Finset (E →+* ℂ_[p])}

theorem bezout (ha : Associated (∏ σ ∈ s, Q.eta (m,σ)) a)
    (hc : ∀ σ ∈ s, Q.ev (m,σ) c ≠ 0) :
    ∃ z x : Q.R, Q.isTeich z ∧ z ≠ 0 ∧
      a^2 ∣ z - ∑ σ ∈ s, Q.coeta (m,σ)^2 * c * x := by
  let y := ∑ σ ∈ s, Q.coeta (m,σ)^2 * c
  have hy (σ) (hσ : σ ∈ s) : Q.ev (m,σ) y ≠ 0 := by
    unfold y
    rw [map_sum,Finset.sum_eq_single_of_mem σ hσ]
    · rw [map_mul,map_pow]
      exact mul_ne_zero (pow_ne_zero _ (Q.ev_coeta_self _)) (hc _ hσ)
    · rintro τ _ h
      rw [map_mul,map_pow,Q.ev_coeta_other (Ne.symm h),zero_pow (by decide : 2 ≠ 0),zero_mul]
  obtain ⟨z,x,hz,hn,_,hd⟩ := Q.common_teich s (fun σ => (m,σ)) 2 y hy
  refine ⟨z,x,hz,hn,?_⟩
  rw [← Finset.sum_mul]
  exact (pow_dvd_pow_of_dvd ha.symm.dvd 2).trans hd

def envelope (s : Finset (E →+* ℂ_[p])) (m : ℕ) (c : Q.R) (g : Strip b) : BProbe L I T.X :=
  T.C.star c (T.joint I 2 univ (fun σ : s => (m,σ.val)) g)

set_option maxHeartbeats 800000 in
private theorem pull_le {g : Strip b} {σ : E →+* ℂ_[p]} (hσ : σ ∈ s) (x : Q.R) :
    T.C.star (Q.coeta (m,σ)^2 * c * x) (block T I d m 2 g) ≤ envelope T I s m c g := by
  have hle : T.C.star c (T.jet I (m,σ) 2 g) ≤ envelope T I s m c g := by
    unfold envelope Frame.joint
    apply T.C.star_mono
    have h := Finset.le_sup (f:=fun τ : s => T.jet I (m,τ.val) 2 g)
      (Finset.mem_univ (⟨σ,hσ⟩ : s))
    exact h
  refine le_trans ?_ hle
  rw [block,Frame.jet,← Coeff.star_mul,← Coeff.star_mul]
  have hd : Q.coeta (m,σ)^2 * c ∣ d^2 * (Q.coeta (m,σ)^2 * c * x) :=
    (dvd_mul_right _ x).trans (dvd_mul_left _ (d^2))
  exact T.C.star_anti (T.stable_block I m 2 g) hd

set_option maxHeartbeats 500000 in
theorem contains (hs : Q.xi m = a*d) (ha : Associated (∏ σ ∈ s, Q.eta (m,σ)) a)
    (hc : ∀ σ ∈ s, Q.ev (m,σ) c ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {b : Budget p} (_ : m ≤ b.shifts)
      {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L Q b) (I : Sector) (g : Strip b),
      block T I d m 2 (g.tilt B) ≤ envelope T I s m c g := by
  obtain ⟨z,x,hz,hn,hd⟩ := bezout ha hc
  let i : Slot p E := (m,Classical.ofNonempty)
  refine ⟨Q.w i z,Q.w_nonneg ..,?_⟩
  intro b hm ι u L T I g
  have hkill : T.C.star (a^2) (block T I d m 2 g) = ⊥ := by
    rw [as_ker T I hs hm le_rfl,Coeff.kill_ker]
  have htilt : block T I d m 2 (g.tilt (Q.w i z)) = T.C.star z (block T I d m 2 g) := by
    rw [block,← T.block_teich I _ _ i hz hn,Coeff.star_swap,block]
  rw [htilt,T.C.star_congr (T.C.kill_dvd hkill hd)]
  refine (T.C.star_sum s (fun σ => Q.coeta (m,σ)^2 * c * x) (block T I d m 2 g)).trans ?_
  exact Finset.sup_le (fun σ hσ => pull_le T I hσ x)


variable {F : Type} [Field F] [NumberField F] [Algebra F E] [FiniteDimensional F E]
  [IsGalois ℚ E] {P : Prism p F} {r : 𝓞 F}

theorem fiber_discount (A : Along (algebraMap F E) P Q)
    (B : ∀ t : E →+* E, Nonempty (Along t Q Q))
    (hr : r^2 = 3) (hF : Module.finrank ℚ F = 2) (m : ℕ) (φ : F →+* ℂ_[p])
    [LinearOrder (fiber (algebraMap F E) φ)] :
    (Module.finrank F E * log ‖(12 : ℂ_[p])‖ - log ‖(discr E : ℂ_[p])‖) / p.val ^ m ≤
      4 * Q.contacts univ (fun σ : fiber (algebraMap F E) φ => (m,σ.val)) := by
  have hc := fiber_log A B hr hF m φ
  rw [Prism.contacts]
  simp only [Prism.w, ← Finset.sum_div, Finset.sum_neg_distrib, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hc]

theorem discount (A : Along (algebraMap F E) P Q)
    (B : ∀ t : E →+* E, Nonempty (Along t Q Q))
    (hr : r^2 = 3) (hF : Module.finrank ℚ F = 2) (m : ℕ) (φ : F →+* ℂ_[p])
    {U : ℝ} (hc : ∀ σ ∈ fiber (algebraMap F E) φ, Q.ev (m,σ) c ≠ 0)
    (hw : ∀ σ ∈ fiber (algebraMap F E) φ, Q.w (m,σ) c = U) :
    ∃ H : ℝ, ∀ {b : Budget p} (_ : m ≤ b.shifts)
      {ι : Type} {u : Ultrafilter ι} {L : Series u}
      (T : Frame L Q b) (I : Sector) {g : Strip b} {D : Band},
      g.High D H →
      (envelope T I (fiber (algebraMap F E) φ) m c g).cap ≤
        Module.finrank F E * (2*g.area - 2*U*D.width) +
          ((log ‖(discr E : ℂ_[p])‖ - Module.finrank F E * log ‖(12 : ℂ_[p])‖) /
           p.val ^ m) * D.width := by
  let S := fiber (algebraMap F E) φ
  let : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
  let f := fun σ : S => (m,σ.val)
  refine ⟨((2:ℕ):ℝ)^2 * Q.contacts univ f + Q.charge 2 univ f c,?_⟩
  intro b hm ι u L T I g D hg
  have hq : Q.charge 2 univ f c = 2 * (Module.finrank F E * U) := by
    unfold Prism.charge
    have hu : (∑ σ : S, Q.w (f σ) c) = ∑ _ : S, U :=
      Finset.sum_congr rfl (fun σ _ => hw σ.val σ.property)
    rw [hu,sum_const,card_univ,
      Fintype.card_coe,fiber_card,nsmul_eq_mul,Nat.cast_ofNat]
  have hdisc := fiber_discount A B hr hF m φ
  have hp := D.width_pos
  rw [envelope,T.cap_star_joint I (σ:=f) (fun _ _ => hm)
    (fun _ _ _ _ he => Subtype.ext (congrArg Prod.snd he))
    (by decide) le_rfl (fun σ _ => hc σ σ.property) hg,
    hq,card_univ,Fintype.card_coe,fiber_card,Nat.cast_ofNat]
  linear_combination D.width * hdisc

end Erdos364.Relative
