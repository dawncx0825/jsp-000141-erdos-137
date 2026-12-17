import UpTensorJoinPage
import UpTensorJoinHistory
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {J : Sector}

/-- A single factory and one tape for the entire tensor. The operations at
a position may vary by letter, but must act by one multiplier on each row. -/
structure Plan (K σ : Type) [Field K] [NumberField K] (G n b : ℕ) (top : ℝ) where
  ι : Type
  [fi : Fintype ι]
  P : Type
  S : ι → Sector
  p : (Fin G → Fin n) → P → Fin b → ι
  e : ℝ
  H : (Fin G → Fin n) → ℝ
  weight : P → ℝ
  I : P → Fin b → Sector
  d : ℕ
  T : Finset P
  J : Sector
  c : Fin b → Cut
  hc : ∀ u, J ≤ (c u).J
  F : Factory K (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (Fin G → Fin n) b e H weight I d T J
  hs : ∀ q l i, S (p q l i) = I l i
  t : ℝ
  ht : 0 ≤ t
  hu : ∀ q, top ≤ levelTop (H q) d
  hv : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t
  init : Tape K ι S t
  ds : Fin G → σ → List (JointPass K p t)
  constant : ∀ r z, ∀ v ∈ ds r z, ∀ i j, i r = j r → gain v T i = gain v T j
  ω : ℝ
  pos : 0 < ω

attribute [instance] Plan.fi
namespace Plan
variable {top : ℝ} (L : Plan K σ G n b top)
    (k : Λ → ℕ) (a : History G σ) (r : Fin G) (z : σ)

def tape := run (fun i s u => play u (L.ds i s)) L.init a G
def snapshot := current (L.tape a) L.F L.hs
def family (k : Λ → ℕ) (base : History G σ → ℝ) (a : History G σ) :=
  packet L.c L.hc (L.snapshot a) k top L.ω
    (fun l => base a + top * Packets.prefixRate K (k l))

def budget :=
  mixedBudget L.F L.S (Output.size L.F.b (L.tape a))
    (accumulated (L.tape a) density) (accumulated (L.tape a) correction) (L.ds r z)

theorem init_eq : L.tape (fun _ => none) = L.init := run_empty _ _ _

theorem next (hf : Filled r.val a) :
    L.tape (Function.update a r (some z)) = play (L.tape a) (L.ds r z) :=
  run_step (fun i s u => play u (L.ds i s)) L.init a r z hf

variable [Profiles] [IsGalois ℚ K] [NeZero b]
    (W : WindowPrice.System K) (M : Fin G → Factor K n) (d : (Fin G → Fin n) → ℝ)

set_option maxHeartbeats 1800000 in
theorem payment (hf : Filled r.val a) (l : Λ) (hm : legal (L.ds r z) (k l))
    (hp : M r = 1) (hd : ∀ q, d q ≤ top) :
    (L.snapshot a).net W (together L.c L.hc M d k top l) ≤
      (L.snapshot (Function.update a r (some z))).net W (together L.c L.hc M d k top l) +
      L.budget a r z := by
  unfold snapshot
  rw [L.next a r z hf]
  refine joint_list (L.tape a) (L.ds r z) L.F L.hs W L.ht L.hu L.hv _ ?_ ?_ ?_ le_rfl
  · rintro (j|j)
    · exact hm
    exact Or.inl rfl
  · rintro (j|j)
    · exact le_rfl
    exact hd _
  · intro v hv
    rintro (j|j)
    · exact modrow_row L.c L.hc _ _ _ _
    exact tensor_row L.c L.hc M d _ _ hp (L.constant r z v hv)
end Plan
end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms Plan.next
#print axioms Plan.payment
