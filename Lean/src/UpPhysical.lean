import UpGrowing
import ScalarCharges
import UpTable
import UpSchedule

namespace Erdos137.Up
open NumberField Module Filter Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band
open scoped Classical
noncomputable section

variable {X : ℕ} {ε : ℝ} {K : Type} [Field K] [NumberField K]
    (a : Choice K X ε) [NeZero a.M]
    {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra K E] [Algebra F E] [IsGalois ℚ E] [IsGalois F E]
    [IsTotallyComplex E] [IsTotallyReal F] {ζ : E} (hζ : IsPrimitiveRoot ζ a.M)
    (hF : finrank ℚ F = 2) (hX : 9 ≤ X)
    (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E) (hd : ∀ j, (A j).det ≠ 0)

set_option maxHeartbeats 3000000 in
theorem physical_budget (he : 0 < ε)
    (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (D : ∀ i, Fiber hζ hF i × Cell X → Fiber hζ hF i × Cell X → ℝ) :
    let C := family hζ a.prime a.far hF X A hd
    let R := systems hζ a.prime a.far
    let P := tariffs hζ hF a.prime (xge hX) a.far X A hd D
    let d := (finrank F E:ℝ)
    ∃ k : ℕ, 0 < k ∧ ∀ Λ : ℕ → ℝ, Slow Λ → ∀ᶠ q : ℕ in atTop,
      let n := 2*(a.r*q)
      0 < n ∧ Even n ∧ ∃ z Z w : ℕ, 0 < z ∧ Z+1 = 2^z ∧ 32*(a.r*q) ≤ Z ∧
      (Z:ℝ) ≤ 32*n ∧ 0 < w ∧ 2*Z ≤ k*w ∧
      ∃ p, C.Receipts a.r q Z p ∧
      ∃ Q : Boards hζ a.prime a.far hF X Z,
      BuiltDisplay hζ a.prime a.far hF X A hd a.r q True p Q ∧ ∀ m : ℕ,
      ∃ᶠ t in atTop, (X:ℝ) < t ∧
        physicalPrice hζ a.prime a.far hF X A hd Q a.r q w k t + finrank ℚ E * lineTotal C R P Q a.r n m w k t +
          Real.log (Λ n) *
          packetMass hζ a.prime a.far C (fun i => i.val)
            (fun i j => baseEquiv hF ((C.slice i).label j)) Q a.r n w k t ≤
        2*d*(n+1)*n^2*(Trace.profile X).A + index n/2*edgeVolume F E +
          3*ε*(2*d)*index n := by

  intro C R P d
  obtain ⟨k,hk,hs⟩ := charge_schedule a hζ hF hX A hd he hg D
  refine ⟨k,hk,fun Λ hl => ?_⟩
  let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
  have hi (i : Clusters hζ) : Function.Injective (act i) := by
    intro j l he
    exact Subtype.ext ((baseEquiv hF).injective he)
  have ho (i : Clusters hζ) (j : C.J i) :
      (orbit a.prime a.far i.val).side ((C.slice i).side j) = hζ.autToPow ℚ (act i j) := by
    exact orientation_at hζ a.prime a.far (show owner hζ (act i j) = i from
      (show Fiber hζ hF i from j).property)
  have hu := metric_slow hζ a.prime a.far C (fun i => i.val) act hi ho a.r k Λ ε hl he
  have hu' : Tendsto (fun q : ℕ => 2*(a.r*q)) atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro q
    exact (Nat.le_mul_of_pos_left q a.pos).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  filter_upwards [hs,hu'.eventually hu] with q hq hmetric
  intro n
  obtain ⟨hn,hv,z,Z,w,hz,hdz,hlz,hb,hw,hk',p,hp,Q,hQ,hh⟩ := hq
  refine ⟨hn,hv,z,Z,w,hz,hdz,hlz,hb,hw,hk',p,hp,Q,hQ,fun m => ?_⟩
  apply (hh m).mono
  rintro t ⟨ht,ht'⟩
  refine ⟨ht,?_⟩
  have hm := hmetric Z w hb X Q t ((xge hX).trans ht.le)
  have hd' : (finrank ℚ E:ℝ) = 2*d := by
    rw [← finrank_mul_finrank ℚ F E,hF,Nat.cast_mul,Nat.cast_ofNat]
  rw [hd'] at hm
  rw [hQ.display.physical_eq a.odd w k hk' t ht.le]
  rw [add_right_comm (average C p)]
  exact (add_le_add ht' hm).trans_eq (by dsimp only [n,d]; ring)

end
end Erdos137.Up
#print axioms Erdos137.Up.physical_budget
