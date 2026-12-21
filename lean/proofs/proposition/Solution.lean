import Target
import Small
import Three

/- The theorem is due to Oswin Aichholzer, Franz Aurenhammer, Ferran Hurtado
and Hannes Krasser, Towards compatible triangulations, Theorem 2.
See also the Open Problems Project, problem 38, and H. D. Bui,
arXiv:2508.04602v1, Theorem 1.2.

We give a construction using visibility on the hull. With three interior
points, matching visible sides gives three transitions and a central face.
When matching fails, four transitions trace a tree in both drawings.
Cancellation of directed edges gives a signed ray count, from which we
derive exact coverage and the closed intersection condition.
-/
theorem wishpool_solution : wishpool_target_prop := by
  intro n p q hn gp gq eq hk
  by_cases hs : n - (ctBoundary p).ncard ≤ 2
  · exact CT.small hn gp gq eq hs
  · exact CT.three hn gp gq eq (by omega)
