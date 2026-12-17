import ScalarPrices

/- Unordered contact as the potential of the layer-by-layer updates.
The symmetric matrix κ already includes the Frobenius discounts. -/
namespace Erdos137.Scalar
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

def contactForm (κ : ι → ι → ℝ) (f g : ι → ℝ) : ℝ :=
  ∑ i, f i * ∑ j, κ i j * g j

def contact (κ : ι → ι → ℝ) (f : ι → ℝ) := contactForm κ f f / 2

theorem contact_symm {κ : ι → ι → ℝ} (hs : ∀ i j, κ i j = κ j i)
    (f g : ι → ℝ) : contactForm κ f g = contactForm κ g f := by
  simp only [contactForm,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [hs i j]
  ring

theorem contact_add (κ : ι → ι → ℝ) (f g h : ι → ℝ) :
    contactForm κ (f+g) h = contactForm κ f h + contactForm κ g h := by
  simp only [contactForm,Pi.add_apply,add_mul,sum_add_distrib]

theorem contact_scale (κ : ι → ι → ℝ) (f : ι → ℝ) (r : ℝ) :
    contact κ (fun i => r*f i) = r^2*contact κ f := by
  simp only [contact,contactForm, ← mul_div_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

variable [DecidableEq ι]

theorem contact_increment {κ : ι → ι → ℝ} (hs : ∀ i j, κ i j = κ j i)
    (hz : ∀ i, κ i i = 0) (f : ι → ℝ) (i : ι) :
    contact κ (f+Pi.single i 1) - contact κ f = ∑ j, κ i j*f j := by
  let u : ι → ℝ := Pi.single i 1
  have hp (g : ι → ℝ) : contactForm κ u g = ∑ j, κ i j*g j := by
    unfold contactForm
    rw [sum_eq_single i]
    · simp [u]
    · intro j _ hji
      simp [u,Pi.single_eq_of_ne hji]
    · simp
  have hu : contactForm κ u u = 0 := by
    rw [hp,sum_eq_single i]
    · simp [hz]
    · intro j _ hji
      simp [u,Pi.single_eq_of_ne hji]
    · simp
  change contact κ (f+u) - _ = _
  unfold contact
  rw [contact_add,contact_symm hs f (f+u),contact_add,contact_symm hs u (f+u),
    contact_add,contact_symm hs f u,hp,hu]
  ring

theorem contact_path {κ : ι → ι → ℝ} (hs : ∀ i j, κ i j = κ j i)
    (hz : ∀ i, κ i i = 0) (r : ℕ) (m : ℕ → ι → ℝ) (k : ℕ → ι)
    (hm : ∀ h < r, m (h+1) = m h + Pi.single (k h) 1) :
    (∑ h ∈ range r, ∑ j, κ (k h) j*m h j) = contact κ (m r)-contact κ (m 0) := by
  rw [← sum_range_sub (fun h => contact κ (m h)) r]
  refine sum_congr rfl fun h hh => ?_
  rw [hm h (mem_range.mp hh)]
  exact (contact_increment hs hz _ _).symm

/-- A symmetric-power price identity with separate paths for the
rank-two pivots and the subsequent increases of the common mean. -/
theorem contact_prices {K : Type*} [NormedField K] {κ : ι → ι → ℝ}
    (hs : ∀ i j, κ i j = κ j i) (hz : ∀ i, κ i i = 0)
    (n r s : ℕ) (m M : ℕ → ι → ℝ) (k l : ℕ → ι)
    (hm : ∀ h < r, m (h+1) = m h + Pi.single (k h) 1)
    (hM : ∀ h < s, M (h+1) = M h + Pi.single (l h) 1)
    (h0 : m 0 = 0) (hstart : M 0 = fun i => (n/2:ℝ)*m r i)
    (w : ℕ → ℝ) (a c d : ℕ → K) (ha : ∀ j, a j ≠ 0) (hd : ∀ j, d j ≠ 0)
    (hdet : ∀ h < r, w h*price (a h*d h) = ∑ j, κ (k h) j*m h j) :
    (∑ j ∈ range r, w j*(∑ h ∈ range n, price (layer n h (a j) (c j) (d j)).det)) +
      (n+1)*(∑ h ∈ range s, ∑ j, κ (l h) j*M h j) =
      index n*((∑ j ∈ range r, w j*price (a j))-contact κ (m r)/2)+(n+1)*contact κ (M s) := by
  have hc : (∑ h ∈ range r, w h*price (a h*d h)) = contact κ (m r) := by
    rw [sum_congr rfl (fun h hh => hdet h (mem_range.mp hh)),contact_path hs hz r m k hm,h0]
    simp [contact,contactForm]
  rw [contact_path hs hz s M l hM,hstart,contact_scale,← hc]
  exact price_total n _ w a c d ha hd _

end
end Erdos137.Scalar
