import PriceSharedPace
import PriceImprove


namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Erdos364.Relative Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ}
  (V U : Whole m k → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → Fin (n+1) → ℕ) (f : Flag F) {χ : ℂ_[v.resPrime]} {ω : ℝ}
  (hω : 0 ≤ ω) (hχ : ‖χ‖ = Real.exp (-ω))
  (z : Fin 2 → 𝓞 E)
  (Y : γ → Fin (n+1) ⊕ Whole m k → 𝓞 E) (a : Whole m k → γ)
  (o : Option (Whole m k) → ℕ) (C : ℝ)

def SharedLen (P : Prism v.resPrime E) (D : Band) (value : ℝ) : Prop :=
    ∃ (N : ℕ) (c : ℝ), 0 ≤ c ∧ (n:ℝ)/2*f.w ≤ c ∧ ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget v.resPrime}
      (T : Jets.Frame L P b) (I : Sector) (R H : ℝ)
      (top : Option (Whole m k) → ℝ) (s e l : ℕ), s ≠ 0 →
      r ≤ b.shifts → 2*N ≤ b.n → R ≤ H → D.hi * H ≤ b.energy →
      Pace o top R c → 
      (∀ i j, 2*marks v r X t (V i) j ≤ b.n) →
      (∀ i j, 2*marks v r X t (U i) j ≤ b.n) →
      (∀ i j, marks v r X t (V i) j * (natDepth v.resPrime s /
        (v.resPrime.val:ℝ)^j.1.val) ≤ D.lo * (H-R)) →
      (∀ j ≤ r, D.hi * R ≤ e * threshold v.resPrime j) →
      (∀ i j, e*marks v r X t (V i) j ≤ l) → ∀ hd : l ≤ b.n,
      ∃ Q : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → ModO E (v.resPrime.val ^ l)),
        Q.Ceil R ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤
          (actualRegister v T I V r X t (sources v (b:=b) a (Fin (n+1) ⊕ Whole m k)) D H).pull
            (scaleTuple s) ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤
          tapRows I (v.resPrime.val^b.n) univ (hotRows f Y) (panelDepth top R n f γ) ∧

        value + D.len * (scalarMass v U r X t (fun i => top (some i)) +
          (depthSum d:ℝ)*top none) ≤ Q.cap

variable {v V U r X t d f Y a o}

set_option maxHeartbeats 1100000 in
omit [IsGalois ℚ E] [IsGalois F E] in
theorem SharedPaced.improve {gain value ε ρ : ℝ} {D : Band}
    (h : SharedPaced v V U r X t d f Y a o P ω gain)
    (ha : Function.Injective a) (hl : 1 ≤ D.lo) (hh : D.hi ≤ v.resPrime.val * D.lo)
    (hε : 0 < ε) (hρ : ∀ x ∈ D, |ω - x*f.w| ≤ ρ) (hρ' : ρ ≤ 1)
    (hv : value ≤ D.width * (gain - depthSum d * (n/2*ρ + ε) - ε)) :
    SharedLen v V U r X t d f Y a o P D value := by
  obtain ⟨N,c,hc,hf,h⟩ := h
  refine ⟨N,c,hc,hf,?_⟩
  intro ι u L b T I R H top s e l hs hr hn hH hb hp hj hk hg he he' hd
  have ht (i) : 0 ≤ top i := by linarith only [hp.lo i,hc]
  have hR : 0 ≤ R := by linarith only [ht none,hp.hi none,hc]
  have hm : 0 ≤ scalarMass v U r X t (fun i => top (some i)) + depthSum d * top none :=
    add_nonneg (sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (ht _))
      (mul_nonneg (Nat.cast_nonneg _) (ht _))
  have hq := improve_gain v T I V r X (sources v (b:=b) a (Fin (n+1) ⊕ Whole m k)) t
    univ (hotRows f Y) (panelDepth top R n f γ) s hd hR hH (sources_onto v ha) D hh hb hm hε
    (gain:=gain - depthSum d * (n/2*ρ + ε))
  suffices hs' : ∃ Q : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → ModO E (v.resPrime.val ^ l)),
        Q.Ceil R ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤
          (actualRegister v T I V r X t (sources v (b:=b) a (Fin (n+1) ⊕ Whole m k)) D H).pull
            (scaleTuple s) ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤
          tapRows I (v.resPrime.val^b.n) univ (hotRows f Y) (panelDepth top R n f γ) ∧
        D.width * (gain - depthSum d * (n/2*ρ + ε) - ε) +
          D.len * (scalarMass v U r X t (fun i => top (some i)) +
          (depthSum d:ℝ)*top none) ≤ Q.cap by
    obtain ⟨Q,q₁,q₂,q₃,q₄⟩ := hs'
    exact ⟨Q,q₁,q₂,q₃,(add_le_add hv le_rfl).trans q₄⟩
  apply hq
  intro B hB
  obtain ⟨h₁,h₂⟩ := Band.le_iff.mp hB
  obtain ⟨Q,q₁,q₂,q₃,q₄⟩ := h T I B R H top ρ ε s e l hs hr hn hH
    ((mul_le_mul_of_nonneg_right h₂ (hR.trans hH)).trans hb)
    hp (hl.trans h₁) hε (hρ B.lo ⟨h₁,B.lt.trans_le h₂⟩) hρ'
    (h₂.trans (hh.trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)))) hj hk
    (fun i j => (hg i j).trans (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hH)))
    (fun j hj => (mul_le_mul_of_nonneg_right h₂ hR).trans (he j hj)) he' hd
  exact ⟨Q,q₁,q₂,q₃,le_trans (le_of_eq (by ring)) q₄⟩
end
end Erdos137.Price
#print axioms Erdos137.Price.SharedPaced.improve
