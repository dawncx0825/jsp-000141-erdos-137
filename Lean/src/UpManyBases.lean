import UpBalanced

namespace Erdos137.Up
open Erdos137.Relative Erdos364 Erdos364.Stability Erdos364.Quadratic
open NumberField Finset Real Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative
open NeutralSubstitution (Row Box logBand logBand_lo logBand_hi)
open scoped Classical
noncomputable section
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K] {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i)
  [Field E] [NumberField E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
  [IsGalois F E] {r : 𝓞 F} (hr : r^2=3)
  (S : Finset (FinPlace E)) (hs : baseSupport E a ⊆ S)
  (φ : Gal(E/ℚ)) (L : Band → Row E → Prop)

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "W" => flagMass S fl
local notation "p" => poleMark (F:=F) φ q

def passes (D : Band) (Δ ε : ℝ) : Prop :=
  ∃ (T : Finset (FinPlace E)) (n : FinPlace E → ℕ) (b : FinPlace E → Gal(E/F)),
    Disjoint S T ∧ (∀ v ∈ T, v.abv (p (b v)) ≤ 1) ∧
    balanced T n b (2*Δ*D.lo) (ε/2*D.lo) ∧
    ∀ x : Row E, x ≠ 0 → (∀ v, (localBoxes φ D S T fl (p ∘ b) n v).Contains v x) →
      (∀ v : InfinitePlace E, ∀ j, v (x j) ≤ exp (-((Δ-ε)*D.lo))) → L D x

include h in
theorem passes_box (D : Band) {Δ ε : ℝ} (he : 0 < ε)
    (hn : (D.hi-D.lo)*W ≤ ε*D.lo)
    (hf : ∀ x : Row E, x ≠ 0 → weighted S (flagLine φ D fl x) ≤ W/2-2*ε)
    (hc : passes (a:=a) (q:=q) (i:=i) hr S φ L D Δ ε) :
    ∃ B V, Boxes (directions φ S fl p) B V (↑S) L D D.lo (Δ-ε) (ε/2) (Δ+W/2+2*ε) := by
  obtain ⟨T,n,b,hd,hy,hb,hm⟩ := hc
  have hu (x : Row E) (hx : x ≠ 0) :=
    balance_estimate T n b p hb x (pole_half h φ x hx)
  have hnz : (1 : Row E) ≠ 0 := one_ne_zero
  obtain ⟨h₁,h₂,_⟩ := hu 1 hnz
  refine ⟨_,_,mixed_boxes φ D S T fl (p ∘ b) n p L he hd hy
    (fun v _ => ⟨b v,rfl⟩) hn (by linarith) (by linarith) hf ?_ hm⟩
  intro x hx
  linarith [(hu x hx).2.2]

include h hs in
theorem bases_uniform :
    ∃ R : ℝ, 0 < R ∧ ∀ {ε Δ g : ℝ}, 0 < ε → ε ≤ R →
      (exp (g+g)-1)*W ≤ ε → ∀ (hg : 0 < g),
      (∀ {D D' : Band} {x}, D' ≤ D → L D x → L D' x) →
      (∀ᶠ t in atTop, passes (a:=a) (q:=q) (i:=i) hr S φ L (logBand (add_pos hg hg) t) Δ ε) →
      ∃ N : ℕ, ∀ᶠ t in atTop, ∃ j : Fin N, spansAt L (logBand hg (t+j.val*g+g)) := by
  obtain ⟨hw,hst⟩ := h.stable_above (algebraMap K E)
  have hu : (algebraMap F E (r:F))^2 = 3 := by
    rw [← map_pow,show (r:F)^2 = 3 by change (algebraMap (𝓞 F) F r)^2=3; rw [← map_pow,hr,map_ofNat], map_ofNat]
  obtain ⟨R,hrp,hrm⟩ := flag_margin hr a (algebraMap K E q)
    (i ∘ belowPlace (algebraMap K E)) hw hst hu
  refine ⟨R,hrp,?_⟩
  intro ε Δ g he hε hs' hg hres hh
  apply bases_from_boxes (directions φ S fl p) (↑S) L S.finite_toSet hg hres
    (d:=Δ-ε) (U:=Δ+W/2+2*ε) (half_pos he)
  filter_upwards [hh] with t ht
  apply passes_box h hr S φ L _ he _ _ ht
  · rw [logBand_hi,logBand_lo]
    linarith [mul_le_mul_of_nonneg_right hs' (exp_pos t).le]
  · intro x hx
    linarith [hrm S hs φ (logBand (add_pos hg hg) t) x hx]

end
end Erdos137.Up
#print axioms Erdos137.Up.passes_box
#print axioms Erdos137.Up.bases_uniform
