import ScalarFrameTile

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) (I : Sector) {s : Jets.Slot p K}

/-- No ordering of the layer depths is required. At each division by
the branch generator the first layer is retained in its kernel while
the remaining orders all decrease by one. -/
theorem layers_le (hs : s.1 ≤ b.shifts) (N : ℕ) (hN : N ≤ b.n)
    (g : ℕ → Strip b) (Q : BProbe L I T.X)
    (hq : ∀ j < N, T.jet I s (j+1) (g j) ≤ Q) :
    ∑ j ∈ range N, (g j).area ≤ Q.cap := by
  induction N generalizing g Q with
  | zero => simpa using cap_nonneg Q
  | succ N ih =>
    have h₁ : T.jet I s 1 (g 0) ≤ T.C.ker (P.eta s) Q := by
      refine T.C.le_ker.mpr ⟨hq 0 (Nat.succ_pos _),?_⟩
      rw [T.one_eq_ker I hs,Coeff.kill_ker]
    have h₂ : ∀ j < N, T.jet I s (j+1) (g (j+1)) ≤ T.C.star (P.eta s) Q := by
      intro j hj
      rw [← jet_cancel T I s (show j+1+1 ≤ b.n by omega)]
      exact T.C.star_mono _ (hq (j+1) (by omega))
    rw [sum_range_succ',← T.C.cap_add (P.eta s)]
    exact add_le_add (ih (by omega) (fun j => g (j+1)) _ h₂)
      ((T.cap_one I hs _).symm.trans_le (cap_mono h₁))

def stack (s : Jets.Slot p K) (N : ℕ) (g : ℕ → Strip b) :=
  (range N).sup fun j => T.jet I s (j+1) (g j)

theorem stack_le (hs : s.1 ≤ b.shifts) {N : ℕ} (hN : 2*N ≤ b.n)
    {g : ℕ → Strip b} {f : Strip b} (hg : ∀ j < N, g j ≤ f) :
    stack T I s N g ≤ T.jet I s N f :=
  Finset.sup_le fun j hj => (T.jet_mono I _ _ (hg j (mem_range.mp hj))).trans
    (jet_order T I hs hN (mem_range.mp hj) f)

theorem stack_cool (s : Jets.Slot p K) (N : ℕ) (g : ℕ → Strip b)
    {d : ℝ} (hd : 0 ≤ d) :
    (stack T I s N g).cool d = stack T I s N (fun j => (g j).cool d) := by
  simp only [stack,cool_finset_sup,T.jet_cool I _ _ _ hd]

theorem stack_cap (hs : s.1 ≤ b.shifts) {N : ℕ} (hN : N ≤ b.n)
    (g : ℕ → Strip b) {d : ℝ} (hd : 0 ≤ d) :
    ∑ j ∈ range N, ((g j).cool d).area ≤ ((stack T I s N g).cool d).cap := by
  rw [stack_cool T I s N g hd]
  exact layers_le T I hs N hN _ _ (fun j hj => Finset.le_sup
    (f:=fun a => T.jet I s (a+1) ((g a).cool d)) (mem_range.mpr hj))

end
end Erdos137.Scalar.Frame.Cold
