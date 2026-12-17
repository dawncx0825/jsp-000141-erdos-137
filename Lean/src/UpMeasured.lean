import UpPredict
import UpDispersion
import GeomTariffSupply

namespace Erdos137.Up
open NumberField Finset Erdos137.Price Erdos137.Scalar Erdos137.Relative
open OAI.NumberTheory.Beal
open scoped Classical BigOperators
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {M X Z : ℕ}
  [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) (t : ℝ)
  {I : Type} [Fintype I] (V : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))

def past (old : Parts X Z → ℝ) :=
  ∑ i, ∑ l,
    let p := packet hζ 1 t ((D i).V l)
    (portion l)⁻¹ * (p.C + p.R * old l / (Fintype.card Gal(E/ℚ):ℝ))

def allMarkers (W : ℝ) (old : Parts X Z → ℝ) :=
  ∑ i, ∑ l, marker (Fintype.card Gal(E/ℚ)) (differentSum hζ) (portion l) W (old l)
    (packet hζ 1 t ((D i).V l))

theorem all_markers (W : ℝ) (old : Parts X Z → ℝ) :
    allMarkers hζ t V fee D W old =
      W * (∑ i, (packet hζ 1 t (V i)).R) + (∑ i, fee i) + past hζ t V fee D old := by
  unfold allMarkers past
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => (D i).total W old

variable (P : WindowPrice.System E)
  (n : ℕ) (T : Profile) (U : I → Actual E) (s : GraphScale I I) (det rate : ℝ)

/-- At each precision use one system for all three readings. The old log
lengths and W are sector means, while L varies with the prefix. -/
structure Trial (η : ℝ) where
  k : ℕ
  R : Fin (k+1) → Reading E
  W : ℝ
  L : Fin (k+1) → ℝ
  old : Parts X Z → ℝ
  top : Option I → ℝ
  tests : ∀ i, (R i).Supplies P
  cold :
    let pred := predict n ((Module.finrank ℚ E:ℝ)) T (fun j => packet hζ 1 t (U j)) s
    let d := reduced n ((Module.finrank ℚ E:ℝ)) T (fun j => packet hζ 1 t (U j)) top
    (𝔼 i, (R i).change P) ≤ (𝔼 i, (pred (W-L i) d - pred (W-L i) top)) + η
  paid : (𝔼 i, (R i).fee) ≤ allMarkers hζ t V fee D W old + η
  hot :
    let p := fun i => packet hζ 1 t (V i)
    (𝔼 i, (past hζ t V fee D old + L i * ∑ j, (p j).R)) + rate -
      s.flags - graphDet det p s - η ≤ (𝔼 i, (R i).loss P)

theorem trials_graph
    (he : 0 < (Module.finrank ℚ E:ℝ))
    (hr : (∑ i, (packet hζ 1 t (V i)).R) =
      (Module.finrank ℚ E:ℝ)*(n+1)*n*T.R + ∑ i, (packet hζ 1 t (U i)).R)
    (volume : ℝ)
    (hv : volume + (∑ i, (packet hζ 1 t (U i)).C) - (∑ i, (packet hζ 1 t (V i)).C) ≤ rate)
    (h : ∀ η : ℝ, 0 < η → Nonempty (Trial hζ t V fee D P n T U s det rate η)) :
    let p := fun i => packet hζ 1 t (V i)
    let f := fun j => packet hζ 1 t (U j)
    GraphTests (volume + ∑ j, (f j).C) s.flags (graphDet det p s)
      (graphBlocks n ((Module.finrank ℚ E:ℝ)) T f s) (∑ i, fee i) (∑ i, (p i).C) (∑ i, (p i).R) := by
  intro p f
  apply graphOfCalibration (P:=P)
  intro η hη
  obtain ⟨a⟩ := h η hη
  refine ⟨a.k,a.R,a.W,𝔼 i, a.L i,past hζ t V fee D a.old,a.tests,?_,?_,?_⟩
  · exact a.cold.trans_eq (congrArg (· + η) (cold_average n ((Module.finrank ℚ E:ℝ)) T p f s he hr a.W a.L a.top))
  · exact a.paid.trans_eq (congrArg (· + η) (all_markers hζ t V fee D a.W a.old))
  · have hh := a.hot
    dsimp only at hh
    rw [expect_add_distrib,expect_const univ_nonempty,← expect_mul] at hh
    apply le_trans _ hh
    dsimp only [p,f]
    linarith only [hv]

end
end Erdos137.Up
#print axioms Erdos137.Up.all_markers
#print axioms Erdos137.Up.trials_graph

