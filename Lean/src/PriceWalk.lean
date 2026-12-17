import PriceSigned
import PriceRefill

namespace Erdos137.Price
open Real NumberField Erdos137.Relative Erdos137.Up Erdos137.Scalar
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K]
  {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) (P : Prism v.resPrime E) (D : ℕ) (T t : ℝ)

def marks (S : Actual E) (x : Branch E D) :=
  cutVal T x.2 ((v.resPrime.val:ℝ)^x.1.val/t) S

structure Walk (v : FinPlace E) (D : ℕ) (T t : ℝ) (S : Actual E) where
  r : ℕ
  m : ℕ → Branch E D → ℕ
  k : ℕ → Branch E D
  first : m 0 = 0
  last : m r = marks v D T t S
  next : ∀ s < r, ∀ i, m (s+1) i = m s i + if i = k s then 1 else 0

variable {v D T t} in
def Walk.cost {S : Actual E} (R : Walk v D T t S) (P : Prism v.resPrime E) :=
  ∑ s ∈ Finset.range R.r, P.w (realSlot v (R.k s)) (accrued P (realSlot v) (R.m s) (R.k s))

include hm hg hu in
theorem walk_exists (S : Actual E) :
    ∃ R : Walk v D T t S, R.cost P = chargeAt hζ T S v D t := by
  obtain ⟨r,m,k,h₀,hr,hs,hp⟩ := priced_path P (realSlot v (D:=D)) (realSlot_inj v)
    0 (marks v D T t S) (fun _ => Nat.zero_le _)
  refine ⟨⟨r,m,k,h₀,hr,fun s h i => by rw [hs s h i]; congr 2⟩,?_⟩
  have hk : kernel hζ v (D:=D) = (fun i j => P.w (realSlot v i) (P.eta (realSlot v j))) :=
    funext fun i => funext fun j => kernel_eq hζ hm hg hu v P i j
  rw [chargeAt,hk]
  refine hp.trans ?_
  simp [contact,contactForm,marks]

include hm hg hu in
theorem actual_excess {I : Type} [Fintype I] (V U : I → Actual E) :
    ∃ (X : ∀ i, Walk v D T t (V i)) (Y : ∀ i, Walk v D T t (U i)),
      (∑ i, ((Y i).cost P - (X i).cost P)) = excess hζ V U T v D t := by
  choose X hx using fun i => walk_exists hζ hm hg hu v P D T t (V i)
  choose Y hy using fun i => walk_exists hζ hm hg hu v P D T t (U i)
  exact ⟨X,Y,by simp only [excess,hx,hy]⟩

end
end Erdos137.Price
#print axioms Erdos137.Price.actual_excess
