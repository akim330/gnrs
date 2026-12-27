import Proofs.Combinatorics.GNRSDiscLine

/-!
# A minimum region carrying the splitting path

Fix two nonconsecutive boundary vertices linked away from the other
boundary vertices T. Minimize a set H carrying such a path subject to
every component outside H meeting T. Any vertex of H touching the
exterior is now mandatory on every path in H between the fixed ends.
This gives a short alternative to the bridge selection argument in
the appendix to arXiv:1207.6927.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S T D H : Set V} {a c x y z : V}
  {P : List V}

/-- Every vertex of D can reach a specified terminal while staying in D. -/
def Access (G : SimpleGraph V) (D T : Set V) : Prop :=
  ∀ x ∈ D, ∃ t ∈ T, Via G D x t

/-- A vertex whose removal destroys the connection in H. -/
def required (G : SimpleGraph V) (H : Set V) (a c : V) : Set V :=
  {y | ¬ Via G (H \ {y}) a c}

lemma Access.enlarge (h : Access G (S \ H) T) (hy : y ∈ S \ H)
    (e : G.Adj x y) : Access G (S \ (H \ {x})) T := by
  have sub : S \ H ⊆ S \ (H \ {x}) := sdiff_subset_sdiff_right sdiff_subset
  intro u hu
  by_cases eq : u = x
  · subst u
    obtain ⟨t, ht, p⟩ := h y hy
    exact ⟨t, ht, ((p.mono sub).symm.step hu e.symm).symm⟩
  have off : u ∈ S \ H := ⟨hu.1, fun k => hu.2 ⟨k,eq⟩⟩
  obtain ⟨t, ht, p⟩ := h u off
  exact ⟨t, ht, p.mono sub⟩

/-- The minimum region and the property that will force it to be a path. -/
theorem minimum [Finite V] (p : Via G (S \ T) a c) :
    ∃ H ⊆ S \ T, Via G H a c ∧ Access G (S \ H) T ∧
      ∀ x ∈ H, ∀ y ∈ S \ H, G.Adj x y → x ∈ required G H a c := by
  let F := {H : Set V | H ⊆ S \ T ∧ Via G H a c ∧ Access G (S \ H) T}
  have init : S \ T ∈ F := by
    refine ⟨Subset.rfl, p, ?_⟩
    intro x hx
    exact ⟨x, by_contra fun n => hx.2 ⟨hx.1, n⟩, Via.refl G hx⟩
  obtain ⟨H, ⟨sub,q,k⟩, best⟩ := F.exists_min_image Set.ncard (Set.toFinite _)
    ⟨_, init⟩
  refine ⟨H,sub,q,k,?_⟩
  intro x hx y hy e path
  have next : H \ {x} ∈ F :=
    ⟨sdiff_subset.trans sub, path, k.enlarge hy e⟩
  exact not_lt.mpr (best _ next) (ncard_sdiff_singleton_lt_of_mem hx)

lemma required_on (p : Line G a c P) (s : nodes P ⊆ H) :
    required G H a c ⊆ nodes P := by
  intro y hy
  by_contra off
  have sub : nodes P ⊆ H \ {y} :=
    fun u hu => ⟨s hu, fun eq => off ((show u = y from eq) ▸ hu)⟩
  exact hy (Via.along p.conn sub p.start p.finish)

/-- Convert an actual edge or a connected interior into a connection. -/
lemma Link.via (h : Link G S x z) (hx : x ∈ S) (hz : z ∈ S) : Via G S x z := by
  rcases h with e | ⟨D, s, w⟩
  · exact (Via.refl G hx).step hz e
  obtain ⟨u, hu, xu⟩ := w.left
  obtain ⟨v, hv, zv⟩ := w.right
  exact (((Via.refl G hx).step (s hu) xu).trans
    (Via.along w.conn s hu hv)).step hz zv.symm

lemma bypass (p : Line G a c P) (s : nodes P ⊆ H)
    (h : [x,y,z] <+ P) (jump : Link G (H \ {y}) x z) : y ∉ required G H a c := by
  obtain ⟨l,r⟩ := p.pieces h
  have sub : nodes P \ {y} ⊆ H \ {y} := sdiff_subset_sdiff_left s
  exact fun bad => bad (((l.mono sub).trans (jump.via (sub l.finish)
    (sub r.start))).trans (r.mono sub))

#print axioms Access.enlarge
#print axioms minimum
#print axioms required_on
#print axioms Link.via
#print axioms bypass
end GNRS.Disc
