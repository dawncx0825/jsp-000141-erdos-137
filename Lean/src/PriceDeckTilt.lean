import PriceTiltTuple
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector)
  {α β : Type} [Fintype α] [Fintype β] {D : Band}
  (s : β → Jets.Slot p K) (d : β → α → ℕ) (R : β → Matrix α α P.R)

theorem deck_mul (M : Matrix α α P.R) (g : Strip b) :
    (deck T I s d R g).pull (matrixAct T M) =
      deck T I s d (fun l => R l * M) g := by
  rw [deck,pull_finset_sup,deck]
  exact Finset.sup_congr rfl fun _ _ => sheet_mul ..

variable [DecidableEq α]

theorem deck_scalar (g : Strip b) (x : P.R) (hx : P.isTeich x) (hn : x ≠ 0)
    (v : Jets.Slot p K) :
    (deck T I s d R g).pull (matrixAct T (x • (1:Matrix α α P.R))) =
      deck T I s d R (g.tilt (P.w v x)) := by
  rw [deck_mul,deck,deck]
  refine Finset.sup_congr rfl fun i _ => ?_
  have he : R i * (x • (1:Matrix α α P.R)) = diagonal (fun _ => x) * R i := by
    ext j k; simp [diagonal_mul]
  rw [he,sheet,matrix_pull_mul,pull_finset_sup,sheet]
  apply congrArg (fun A : BProbe L I (prismTuple T α) => A.pull (matrixAct T (R i)))
  refine Finset.sup_congr rfl fun k _ => ?_
  rw [matrix_pull_diag,T.jet_teich I _ _ hx hn,P.teich_w hx _ v]

theorem deck_tilt (H : Matrix α α P.R) (hH : H.det = 1)
    (z : α → P.R) (x : P.R) (hx : P.isTeich x) (hn : x ≠ 0)
    (hz : ∀ i, P.isTeich (z i)) (hzn : ∀ i, z i ≠ 0) (v : Jets.Slot p K)
    (f : α → Strip b) (hf : ∀ i, (f i).High D (P.w v (x*z i)))
    {g : Strip b} (hle : ∀ i, f i ≤ g) (hg : g.On D) :
    (deck T I s d R g).defect ((stripBundle T I f).pull (matrixAct T H)) ≤
      (deck T I s d (fun l => R l * H.adjugate * diagonal z) (g.tilt (P.w v x))).cap := by
  let J := deck T I s d R g
  have hj : (J.pull (matrixAct T H.adjugate)).pull (matrixAct T H) = J := by
    rw [← matrix_pull_mul,adjugate_mul,hH,one_smul,matrix_pull_one]
  refine le_trans (b:=(J.pull (matrixAct T H.adjugate)).defect (stripBundle T I f)) ?_ ?_
  · exact ((congrArg (fun A => A.defect ((stripBundle T I f).pull (matrixAct T H))) hj.symm).trans_le
      (defect_pull_le ..))
  have hq := stripBundle_defect T I (fun i => x*z i) v
    (fun i => P.teich_mul hx (hz i)) (fun i h => mul_ne_zero (P.teich_ne hx hn v) (P.teich_ne (hz i) (hzn i) v)
      (by rw [← map_mul,h,map_zero])) f hf hle hg
    ((pull_mono (matrixAct T H.adjugate) (deck_le T I s d R g)).trans (matrix_whole T I g _))
  have he : diagonal (fun i => x*z i) = diagonal z * (x • (1 : Matrix α α P.R)) := by
    ext i j;by_cases h : i=j <;> simp [h,mul_comm]
  rw [he,matrix_pull_mul,deck_mul,deck_mul,deck_scalar T I _ _ _ _ _ hx hn v] at hq
  unfold J
  rw [deck_mul]
  exact hq
end
end Erdos137.Price
#print axioms Erdos137.Price.deck_tilt
