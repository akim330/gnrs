import Proofs.Combinatorics.GNRSRotateCore
import Proofs.Combinatorics.GNRSEarRoutes

/-!
# Moving the ends of a system of routes

Extend disjoint reserves, attached at the gates of row a, by the
connected sets of `Rotate.shift`. The result is attached at the
prescribed gates of row b and nowhere else on that row. The reserves
may live in another graph, provided it contains the edges of the band.
-/

noncomputable section
open scoped Classical
namespace GNRS.Rotate
open SimpleGraph Disc Set Round Depth Flat Bend

variable {V : Type*} {G H : SimpleGraph V} {m n d a b : ℕ} {S : Set V}
  {F : Family n} {B : Chord n → Set V} {τ : Fin n → Fin n}

/-- The marked sites of a family. -/
abbrev sites (F : Family n) : Finset (Fin n) := F.biUnion id

/-- Rename the ends of every chord. -/
abbrev rename (τ : Fin n → Fin n) (F : Family n) : Family n := F.image (·.image τ)

theorem mem_sites {p : Chord n} {i : Fin n} (hp : p ∈ F) (hi : i ∈ p) : i ∈ sites F :=
  Finset.mem_biUnion.mpr ⟨p,hp,hi⟩

/-- Distinct chords of a matching keep distinct names. -/
theorem rename_inj (h : Matching F) (inj : (sites F : Set (Fin n)).InjOn τ) {p q : Chord n}
    (hp : p ∈ F) (hq : q ∈ F) {i : Fin n} (u : i ∈ p.image τ) (v : i ∈ q.image τ) : p = q := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp u
  obtain ⟨k,hk,e⟩ := Finset.mem_image.mp v
  obtain rfl : k = j := inj (mem_sites hq hk) (mem_sites hp hj) e
  exact h.unique hp hq hj hk

theorem rename_matching (h : Matching F) (inj : (sites F : Set (Fin n)).InjOn τ) :
    Matching (rename τ F) := by
  constructor
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.card_image_of_injOn (inj.mono fun i hi => mem_sites hp hi)]
    exact h.two p hp
  intro p' q' hp' hq' i u v
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hp'
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hq'
  rw [rename_inj h inj hp hq u v]

/-- The old reserves may meet the band only in gates of row a, and the
band's edges must be available in H. -/
theorem move (U : Channel G n d) (r : Ear.Routes H S (U.stop (a-1)) F B) (h : Matching F)
    (few : (sites F).card ≤ m) (wide : 2*m ≤ n) (ha : 1 ≤ a) (long : a+rotateDepth m ≤ b)
    (bd : b ≤ d) (low : S ∩ U.band a (b-a) ⊆ Set.range (U.stop (a-1)))
    (real : ∀ x ∈ U.band a (b-a), ∀ y ∈ U.band a (b-a), G.Adj x y → H.Adj x y)
    (t : Turns (sites F : Set (Fin n)) τ) :
    ∃ B' : Chord n → Set V,
      Ear.Routes H (S ∪ U.band a (b-a)) (U.stop (b-1)) (rename τ F) B' ∧
      Matching (rename τ F) ∧
      (∀ p ∈ F, B p ⊆ B' (p.image τ) ∧ B' (p.image τ) ⊆ B p ∪ U.band a (b-a)) ∧
      ∀ p ∈ F, ∀ z ∈ B' (p.image τ), z ∈ nodes (U.wheel b).rim →
        ∃ i ∈ p, z = U.stop (b-1) (τ i) := by
  obtain ⟨A,w⟩ := shift U t few wide ha long bd
  have inj := t.inj
  have site {p : Chord n} {i : Fin n} (hp : p ∈ F) (hi : i ∈ p) :
      i ∈ (sites F : Set (Fin n)) := mem_sites hp hi
  -- A marked site forces at least 8 rows, so the two rows are different.
  have ab {p : Chord n} (hp : p ∈ F) : a < b := by
    have two := h.two p hp
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
    have := Finset.card_pos.mpr ⟨i,mem_sites hp hi⟩
    unfold rotateDepth at long
    omega
  let N (p : Chord n) : Set V := B p ∪ {z | ∃ i ∈ p, z ∈ A i}
  let B' (q : Chord n) : Set V := {z | ∃ p ∈ F, p.image τ = q ∧ z ∈ N p}
  have eq {p : Chord n} (hp : p ∈ F) : B' (p.image τ) = N p := by
    ext z
    constructor
    · rintro ⟨q,hq,e,m⟩
      have two := h.two p hp
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
      have u : τ i ∈ p.image τ := Finset.mem_image_of_mem _ hi
      exact rename_inj h inj hq hp (e ▸ u) u ▸ m
    exact fun m => ⟨p,hp,rfl,m⟩
  have side {p : Chord n} (hp : p ∈ F) : N p ⊆ B p ∪ U.band a (b-a) := by
    rintro z (m|⟨i,hi,m⟩)
    · exact .inl m
    exact .inr (w.sub i (site hp hi) m)
  -- The last row belongs to the band and the old reserves miss it.
  have rim {p : Chord n} (hp : p ∈ F) {z : V} (m : z ∈ N p)
      (l : z ∈ nodes (U.wheel b).rim) : ∃ i ∈ p, z = U.stop (b-1) (τ i) := by
    have lt := ab hp
    rcases m with m|⟨i,hi,m⟩
    · obtain ⟨j,rfl⟩ := low ⟨(r.route p hp).sub m,.inl ⟨b,by omega,by omega,l⟩⟩
      exact (Set.disjoint_left.mp (U.apart a (by omega) b bd lt.ne)
        (U.stop_rim ha (by omega) j) l).elim
    exact ⟨i,hi,w.rim i (site hp hi) z m l⟩
  -- An old reserve meets a new set only in the common gate of row a.
  have cross {p q : Chord n} (hp : p ∈ F) (hq : q ∈ F) (ne : p ≠ q) {i : Fin n}
      (hi : i ∈ q) : Disjoint (B p) (A i) := by
    apply Set.disjoint_left.mpr
    intro z m l
    obtain ⟨j,rfl⟩ := low ⟨(r.route p hp).sub m,w.sub i (site hq hi) l⟩
    have hj := ((r.route p hp).ends j).mp m
    have ji : j ≠ i := fun e => ne (h.unique hp hq hj (e ▸ hi))
    exact Set.disjoint_left.mp (w.disjoint j (site hp hj) i (site hq hi) ji)
      (w.start j (site hp hj)) l
  refine ⟨B',⟨?_,?_⟩,rename_matching h inj,?_,?_⟩
  · intro q' hq'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq'
    rw [eq hp]
    have old := r.route p hp
    refine ⟨(side hp).trans (union_subset_union_left _ old.sub),?_,?_⟩
    · obtain ⟨i,j,_,e⟩ := Finset.card_eq_two.mp (h.two p hp)
      have hi : i ∈ p := by simp [e]
      have hj : j ∈ p := by simp [e]
      have conn {k : Fin n} (hk : k ∈ p) : (H.induce (A k)).Connected :=
        (w.conn k (site hp hk)).mono fun x y edge =>
          real _ (w.sub k (site hp hk) x.property) _ (w.sub k (site hp hk) y.property) edge
      have one := induce_union_connected old.conn.preconnected (conn hi).preconnected
        ⟨_,(old.ends i).mpr hi,w.start i (site hp hi)⟩
      have two := induce_union_connected one.preconnected (conn hj).preconnected
        ⟨_,.inl ((old.ends j).mpr hj),w.start j (site hp hj)⟩
      have same : N p = B p ∪ A i ∪ A j := by
        ext z
        simp only [N,Set.mem_union,Set.mem_ofPred_eq,e,Finset.mem_insert,Finset.mem_singleton,
          exists_eq_or_imp,exists_eq_left,or_assoc]
      rwa [same]
    intro k
    have lt := ab hp
    constructor
    · intro m
      obtain ⟨i,hi,e⟩ := rim hp m (U.stop_rim (by omega) bd k)
      rw [U.inj (by omega) bd e]
      exact Finset.mem_image_of_mem _ hi
    intro m
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp m
    exact .inr ⟨i,hi,w.stop i (site hp hi)⟩
  · intro p' hp' q' hq' ne'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hq'
    have ne : p ≠ q := fun e => ne' (congrArg _ e)
    rw [eq hp,eq hq]
    apply Set.disjoint_left.mpr
    rintro z (m|⟨i,hi,m⟩) (l|⟨j,hj,l⟩)
    · exact Set.disjoint_left.mp (r.disjoint p hp q hq ne) m l
    · exact Set.disjoint_left.mp (cross hp hq ne hj) m l
    · exact Set.disjoint_left.mp (cross hq hp ne.symm hi) l m
    exact Set.disjoint_left.mp (w.disjoint i (site hp hi) j (site hq hj)
      (fun e => ne (h.unique hp hq hi (e ▸ hj)))) m l
  · intro p hp
    rw [eq hp]
    exact ⟨subset_union_left,side hp⟩
  intro p hp z m l
  exact rim hp (eq hp ▸ m) l

#print axioms mem_sites
#print axioms rename_inj
#print axioms rename_matching
#print axioms move

end GNRS.Rotate
