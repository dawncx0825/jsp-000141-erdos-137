import UpPolarProgramPure
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus NumberField Finset Filter Jets Profile
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Clear
open scoped Classical BigOperators
noncomputable section
variable {K X Y : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
    [Finite Y] [Nonempty Y] {B : Env Y} {n : ℕ} {I : Type} [Fintype I]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)


variable {σ : Type} (c : I → Cut) (o : I → ℝ) (r : ℕ → ℝ)
  (M Q : σ → Matrix (Fin n) (Fin n) (𝓞 K))
  (Φ : σ → I → (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
  (Ψ : I → (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (hx : ∀ s i a, A.Typed (c i).J (Φ s i a)) (hy : ∀ i a, B.Typed (c i).J (Ψ i a))
  (S : σ → Test K A) (T : Test K B)

def programs (s : σ) : RowProgram K A B n I :=
  ⟨c,o,r,M s,Q s,Φ s,Ψ,hx s,hy⟩

local notation "P" => programs c o r M Q Φ Ψ hx hy

theorem program_rows {top : ℝ} (hd : ∀ i, DepthRange (o i) top r)
    (hm : ∀ s, (M s).det ≠ 0) (hl : ∀ s, (Q s).IsLowerTriangular)
    (hq : ∀ s, (Q s).det ≠ 0) (V : Read L.series (fun _ => B))
    (hv : tapsAt L.series B c Ψ (fun i => mid (o i) r) ≤ V) :
    RowSet M Q o r c Φ Ψ (fun s => ((P s).forward (S s) T).read L)
      (fun s => ((P s).reverse (S s) T).read L) V
      (fun s => ((S s).read L).left (fun _ => B) ⊔ (T.read L).right (fun _ => A)) top := by
  refine ⟨hd,hm,hl,hq,hx,hy,?_,?_,fun i => (Finset.sup_le_iff.mp hv i (mem_univ i))⟩
  · intro s
    rw [← read_paired]
    exact (P s).forward_read L (S s) T
  intro s
  rw [← read_paired]
  exact (P s).reverse_read L (S s) T

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.program_rows
