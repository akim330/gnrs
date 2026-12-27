import Proofs.Combinatorics.GNRSRouteTrim
import Proofs.Combinatorics.GNRSBendPlanar

/-!
# Every chord of a crooked transaction reaches the inner region

Choose a route entirely outside I if one exists. It acts as an
annular barrier, so no other chord crosses it, and at least one
of the arcs it cuts off contains no endpoint of a chord forced to
reach I. A smallest such arc would give a peripheral chord.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {p q : Chord n} {U : Boxes V n} {B : Box V}
  {a b x y : Fin n} {I C : Set V}

lemma via_sub (sub : H ≤ G) {u v : V} (h : Via H C u v) : Via G C u v := by
  obtain ⟨A,s,c,hx,hy⟩ := h
  exact ⟨A,s,c.mono fun _ _ e => sub e,hx,hy⟩

lemma Carries.connect (c : Carries G H f p B) (s : H ≤ G)
    (ha : a ∈ p) (hb : b ∈ p) : Via G B.body (f a) (f b) := by
  obtain ⟨u,hu,e⟩ := c.hook _ ha
  obtain ⟨v,hv,d⟩ := c.hook _ hb
  exact ((via_sub s e).trans (Via.along c.conn c.inside hu hv)).trans (via_sub s d.symm)

/-- Every connection between the specified endpoints within the
reserve has to enter I. -/
def Hot (G : SimpleGraph V) (I : Set V) (f : Fin n → V) (U : Boxes V n)
    (p : Chord n) : Prop :=
  ¬ ∃ C ⊆ (U p).body, (G.induce C).Connected ∧ Disjoint C I ∧ ∀ a ∈ p, f a ∈ C

lemma Hot.cross (h : Hot G I f U p) (m : Matching M) (hp : p ∈ M)
    (ha : a ∈ p) (hb : b ∈ p) (ne : a ≠ b)
    (v : Via G ((U p).body \ I) (f a) (f b)) : False := by
  obtain ⟨A,s,c,l,r⟩ := v
  refine h ⟨A,s.trans sdiff_subset,c,Set.disjoint_left.mpr (fun _ k => (s k).2),?_⟩
  intro i hi
  rw [m.pair hp ha hb ne,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact l
  exact r

lemma Hot.access (h : Hot G I f U p) (m : Matching M) (hp : p ∈ M)
    (b : Carries G H f p (U p)) (sub : H ≤ G) (ha : a ∈ p) (d : Disjoint (U p).body C) :
    Access G I C (f a) := by
  obtain ⟨y,hy,ne⟩ := m.other hp ha
  obtain ⟨A,s,c,l,r⟩ := b.connect sub ha hy
  by_contra fail
  apply h.cross m hp ha hy ne
  refine Via.along c ?_ l r
  intro x hx
  exact ⟨s hx,fun xi => fail ⟨x,xi,Via.along c
    (fun _ k => Set.disjoint_left.mp d (s k)) l hx⟩⟩

/-- A cold chord is uncrossed because its entire barrier lies in
its own reserve, away from every route of a different chord. -/
lemma Packing.uncrossed (w : Packing G H f M U) (m : Matching M) (s : Band G H I f)
    (hp : p ∈ M) (cold : ¬Hot G I f U p) : Uncrossed M p := by
  obtain ⟨C,hc,c,d,endpts⟩ := not_not.mp cold
  intro a ha b hb q hq x hx y hy mid back
  have ne : p ≠ q := by
    rintro rfl
    rw [m.pair hp ha hb mid.distinct.2.2,Finset.mem_insert,Finset.mem_singleton] at hx
    exact hx.elim mid.distinct.1.symm mid.distinct.2.1
  have sep := w.apart p hp q hq ne
  apply (s.block mid back C c d (endpts a ha) (endpts b hb)).1
  exact ((w.holds q hq).connect s.sub hx hy).mono
    fun _ u v => Set.disjoint_left.mp sep (hc v) u

/-- Both sides containing hot endpoints contradicts the annular
separation test, even if those endpoints have different partners. -/
theorem Packing.hot (w : Packing G H f M U) (m : Crooked M) (s : Band G H I f) :
    ∀ p ∈ M, Hot G I f U p := by
  apply m.all_hot (fun _ hp => w.uncrossed m.toMatching s hp)
  intro p hp cold a ha b hb _
  obtain ⟨C,hc,c,d,endpts⟩ := not_not.mp cold
  have side (q) (hq : q ∈ M) (h : Hot G I f U q) (x) (hx : x ∈ q) : Access G I C (f x) :=
    h.access m.toMatching hq (w.holds _ hq) s.sub hx
      ((w.apart q hq p hp (fun e => cold (e ▸ h))).mono_right hc)
  by_contra fail
  obtain ⟨l,r⟩ := not_or.mp fail
  unfold ColdSide at l r
  push Not at l r
  obtain ⟨q,hq,h,x,hx,mid⟩ := l
  obtain ⟨t,ht,k,y,hy,back⟩ := r
  exact (s.block mid back C c d (endpts a ha) (endpts b hb)).2
    ⟨side q hq h x hx,side t ht k y hy⟩


#print axioms via_sub
#print axioms Carries.connect
#print axioms Hot
#print axioms Hot.cross
#print axioms Hot.access
#print axioms Packing.uncrossed
#print axioms Packing.hot

end GNRS.Route
