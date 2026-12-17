import UpDirections
import UpFacetsByCluster
import UpSheet

namespace Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative Erdos137.Shift.Band Erdos137.Price
open NumberField Finset Module Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsTotallyReal F] [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  (w k : ℕ) (hw : 2*Z ≤ k*w) (t : ℝ) (ht : (X:ℝ) ≤ t)

set_option maxHeartbeats 1600000

variable (hζ hm hF) (ho : M%2=1) (φ : E →+* ℂ)

def mate (i : Clusters hζ) (b : Bool) (j : Fiber hζ hF i) : Fiber hζ hF i :=
  ⟨spin (partner F φ) b j.val,by
    cases b
    · change owner hζ (baseEquiv hF ((selected_conjugation F φ).exists.choose * j.val.1,j.val.2)) = i
      rw [← baseEquiv_conj hF (conjAt_spec φ) j.val]
      exact (owner_conj hζ hm.one_lt ho (conjAt_spec φ) _).1.trans j.property
    · exact j.property⟩

theorem mate_action (i : Clusters hζ) (b : Bool) (j : Fiber hζ hF i) :
    action hζ hF i (mate hζ hm hF ho φ i b j) =
    turn φ b (action hζ hF i j) := by
  cases b
  · exact (baseEquiv_conj hF (conjAt_spec φ) j.val).symm
  · rfl

theorem other_turn (i : Clusters hζ) :
    other hζ hF φ i = fun b j => turn φ b (action hζ hF i j) := by
  funext b j
  have hc : ComplexEmbedding.IsConj φ
      ((selected_conjugation F φ).exists.choose.restrictScalars ℚ) :=
    (selected_conjugation F φ).exists.choose_spec
  simp only [other,turn,hc.ext (conjAt_spec φ)]

variable {hζ hm hF}

include d hw ht in
theorem cluster_line (hx : 1 ≤ X) (i : Clusters hζ) (l : ℕ) :
    let B := reset (Q i) t
    lineArch hζ hm (action hζ hF i) B w k l φ =
      lineCore hm B w k l (mate hζ hm hF ho φ i) +
      AtCut.tailCost hζ hm (action hζ hF i) B (other hζ hF φ i) w k l := by
  intro B
  rw [other_turn]
  exact line_split hζ hm (action hζ hF i) B w k l hx ht _
    (injective_action hζ hF i) (orient_action hζ hm hf hF Y A hd i) hw
    (d.tags i t l).1 (d.tags i t l).2 φ _ (mate_action hζ hm hF ho φ i)

end
end Erdos137.Up
#print axioms Erdos137.Up.cluster_line
