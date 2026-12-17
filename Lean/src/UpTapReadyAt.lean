import UpTapEvaluate
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Clear
open scoped Classical
noncomputable section
variable {E I N U X : Type} [Field E] [NumberField E]
  [Fintype I] [Fintype N] [Fintype U] [DecidableEq I] [DecidableEq N]
  {A : Env X} (M : I → N → 𝓞 E) (o : N → ℕ) (q : I → ℕ)
  (Y : Bundle E U A) (π : U → N)
  (Φ : (I ⊕ N → 𝓞 E) →ₗ[𝓞 E] (X → 𝓞 E))

variable [Finite X] [Nonempty X] [IsGalois ℚ E] [Profiles]
  (v : FinPlace E) {κ : ℝ} (hk : 0 < κ) (a : ℝ) (B : Band)
  (T : Test E A) (g : Gal(E/ℚ)) (b : ℕ)

def readyAt : Prop :=
  ∀ L : ScaledModel v κ, [L.WindowLaws] →
    ∀ (W : World L.series) (x : W.Val (fun _ => X)), W.Sees (T.read L) x →
    SignalsAt M o q (evalAt Φ x) Y.cut ⟨g⁻¹,B.scale κ hk⟩ (a*(Y.top+1)) b

theorem sends_of_scope (hv : regular M v) (ha : 0 ≤ a)
    (hy : tracks Y π Φ) (hs : readyAt M o q Y Φ v hk a B T g b)
    (H : Matrix U U (𝓞 E)) (d : U → ℕ)
    (hh : ∀ i, 0 < d i → liftRows (algebraMap (𝓞 E) E) (projected π H i) ∈
      scope M o q (d i) b) :
    sends v hk a B Y T g H d := by
  intro L _ W x hx i hi
  rw [tracks_eval Y π Φ hy H x i]
  have ht := mul_nonneg ha (add_nonneg Y.pos zero_le_one)
  intro P k R
  exact feed_scope M o q (evalAt Φ x) hv ht (hs L W x hx) hi (hh i hi) R

theorem projected_main {n : ℕ} {J : Type} [DecidableEq J]
    (H : Matrix (Fin (n+1)) (Fin (n+1)) (𝓞 E)) (i : Fin (n+1)) :
    projected (Sum.inl (β:=J)) H i = Sum.elim (H i) (fun _ => 0) := by
  funext b
  cases b <;> simp [projected,Finset.sum_apply,Pi.single_apply]

theorem projected_unit [DecidableEq U] (i : U) :
    projected π (1 : Matrix U U (𝓞 E)) i = Pi.single (π i) 1 := by
  simp [projected,Matrix.one_apply,ite_smul]

end
end Erdos137.Taps
#print axioms Erdos137.Taps.sends_of_scope
#print axioms Erdos137.Taps.projected_main
#print axioms Erdos137.Taps.projected_unit
