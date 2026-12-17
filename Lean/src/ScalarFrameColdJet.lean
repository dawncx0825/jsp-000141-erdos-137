import ScalarFrameJetIntegral
import PriceTapSpan
import PriceOverlap

namespace Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section

variable {K α β : Type} [Field K] [NumberField K] [Fintype β]
    (Z : (α → 𝓞 K) →ₗ[𝓞 K] (β → 𝓞 K))

def form (m : ℕ) (x : α → 𝓞 K) := modForm m (Z x)

theorem form_span (m : ℕ) {S : Set (α → 𝓞 K)} {x : α → 𝓞 K}
    (hx : x ∈ Submodule.span (𝓞 K) S) :
    form Z m x ∈ Submodule.span (ModO K m) (form Z m '' S) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨_,hx,rfl⟩
  | zero =>
    have he : form Z m 0 = 0 := by
      apply LinearMap.ext
      intro y
      change (∑ i, modO m (Z 0 i) * y i) = 0
      simp
    rw [he]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have he : form Z m (x+y) = form Z m x + form Z m y := by
      ext t
      simp [form,modForm,add_mul,sum_add_distrib]
    rw [he]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have he : form Z m (a • x) = modO m a • form Z m x := by
      ext t
      simp [form,modForm,mul_sum,mul_assoc]
    rw [he]; exact Submodule.smul_mem _ _ hx

theorem form_mod (p n : ℕ) {x y z : α → 𝓞 K} (he : y = x + (p:𝓞 K)^n • z) :
    form Z (p^n) y = form Z (p^n) x := by
  have hz : modO (p^n) ((p:𝓞 K)^n) = 0 := modO_eq_zero.mpr (by rw [Nat.cast_pow])
  apply LinearMap.ext
  intro t
  change (∑ i, modO _ (Z y i)*t i) = ∑ i, modO _ (Z x i)*t i
  simp only [he,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_mul,hz,zero_mul,add_zero]

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) (I : Sector) {s : Jets.Slot p K} {g : Strip b}
  (A : BProbe L I (fun _ => β → b.alphabet K))

def hasJet (s : Jets.Slot p K) (g : Strip b) (j : ℕ) (x : α → 𝓞 K) :=
  ((T.jet I s j g).pull T.lit).pull
    (fun _ => (form Z (p.val^b.n) x).toAddMonoidHom) ≤ A

theorem jet_from_span {j : ℕ} (hs : s.1 ≤ b.shifts)
    {S : Set (α → 𝓞 K)} (hS : ∀ x ∈ S, ∃ k, j ≤ k ∧ 2*k ≤ b.n ∧ hasJet Z T I A s g k x)
    {x y z : α → 𝓞 K} (hx : x ∈ Submodule.span (𝓞 K) S)
    (he : y = x + (p.val:𝓞 K)^b.n • z) : hasJet Z T I A s g j y := by
  unfold hasJet
  rw [form_mod Z p.val b.n he]
  refine span_read T I hs A _ ?_ _ (form_span Z _ hx)
  rintro _ ⟨w,hw,rfl⟩
  exact hS w hw

theorem tap_gives_jet {t : ℝ} (ht : 0 ≤ t) (hg : g.Ceil t)
    (x : α → 𝓞 K) (hx : readsAt I A t (form Z (p.val^b.n) x)) (s : Jets.Slot p K) (j : ℕ) :
    hasJet Z T I A s g j x := by
  unfold hasJet
  rw [pull_pull]
  exact (covered_literal T I _ s j hg ht).trans hx

end
end Erdos137.Scalar.Frame.Polar
