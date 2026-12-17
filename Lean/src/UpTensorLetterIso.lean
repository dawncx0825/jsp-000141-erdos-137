import UpTensorLetterPage
import UpChebEdgeSelect
namespace Erdos137.Calibration.Edge
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open scoped Classical BigOperators
noncomputable section
variable {K Λ : Type} [Field K] [NumberField K] {G n b : ℕ}
    [IsGalois ℚ K] [Profiles] (A B : Packets K Λ G n b)

structure Grouping where
  e : A.Y ≃ B.Y
  iso : A.A.IsIso B.A e
  coords : ∀ u j x, datum (m:=fun _ : Fin G => n) (A.Φ u) j x = datum (m:=fun _ : Fin G => n) (B.Φ u) j (e x)
  prior : ∀ l, A.T l = (B.T l).pull iso.local
  cut : A.c = B.c
  mass : A.ω = B.ω
  price : A.base = B.base

variable {A B} (E : Grouping A B)
  (M : Fin G → Factor K n) (W : WindowPrice.System K)
  (l : Λ) (d : (Fin G → Fin n) → ℝ)

omit [IsGalois ℚ K] [Profiles] in
theorem Grouping.row (u : Fin b) (j : Fin G → Fin n) :
    wordForm (m:=fun _ : Fin G => n) M (A.Φ u) j = (wordForm (m:=fun _ : Fin G => n) M (B.Φ u) j) ∘ E.e := by
  funext x
  simp only [wordForm,Function.comp_apply,datum_expand,E.coords]

theorem Grouping.pull :
    pack (m:=fun _ : Fin G => n) M A.c A.Φ A.typed (A.T l) d =
      (pack (m:=fun _ : Fin G => n) M B.c B.Φ B.typed (B.T l) d).pull E.iso.local := by
  unfold pack batch
  simp only [map_add,map_sum,E.prior]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_
  simp only [Test.tap,Test.pull_run,Cmd.pull]
  exact congrArg (fun z => Test.run (.tap z) (d j))
    (Tap.ext (congrFun E.cut u) (E.row M u j) rfl)

include E in
theorem Grouping.cost :
    measured (m:=fun _ : Fin G => n) M A.c A.Φ A.typed (A.T l) W A.ω (A.base l) d =
    measured (m:=fun _ : Fin G => n) M B.c B.Φ B.typed (B.T l) W B.ω (B.base l) d := by
  unfold measured
  rw [E.pull,W.C_transfer.cost_iso E.iso,E.mass,E.price]
variable (p : Fin G) (t : Fin n) {J : Sector} (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    {R : Type} [Fintype R]
    (r : Λ → Fin n → R → Query K (OtherWords (m:=fun _ : Fin G => n) p t → Vec K b) J)
    (U : Fin n → Page K (OtherWords (m:=fun _ : Fin G => n) p t) b J)
    (ω : ℝ) (credit : Λ → ℝ)
attribute [local instance] Erdos137.Calibration.pageFintype

def groupedCore {X : Fin n → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (E : ∀ i, Env (X i)) (f : ∀ i, Fin b → OtherWords (m:=fun _ : Fin G => n) p t → X i → 𝓞 K)
    (hf : ∀ i u j, (E i).Typed (c u).J (f i u j))
    (T : Λ → ∀ i, Test K (E i)) (marg : Λ → ℝ) : Packets K Λ G n b where
  Y := ∀ i, X i
  A := Env.pi E
  c := c
  Φ := letters (m:=fun _ : Fin G => n) p t f
  typed := letters_typed (m:=fun _ : Fin G => n) p t E c f hf
  T := fun l => letterPrior (m:=fun _ : Fin G => n) p E (T l)
  ω := ω
  base := marg

def grouped : Packets K Λ G n b :=
  @groupedCore K Λ _ _ G n b p t c ω (fun i => (U i).Ω)
    (fun i => pageFintype (U i)) (fun i => (U i).ne)
    (fun i => (U i).env) (@values (Fin G) (fun _ => n) p t K _ _ b J U)
    (@typed_values (Fin G) _ _ (fun _ => n) p t K _ _ _ _ b J c hc U) (fun l => @beforeRows (Fin G) (fun _ => n) p t K _ _ b J R _ (r l) U)
    (fun l => 𝔼 i, ((U i).base / pageScale (m:=fun _ : Fin G => n) p t b ω + credit l))

theorem grouped_pay (h : Grouping A (grouped p t c hc r U ω credit)) :
    measured (m:=fun _ : Fin G => n) M A.c A.Φ A.typed (A.T l) W A.ω (A.base l) d =
    pagePay (m:=fun _ : Fin G => n) p t M c hc (r l) U W ω (credit l) d := h.cost M W l d

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Grouping.cost
#print axioms Erdos137.Calibration.Edge.grouped_pay
