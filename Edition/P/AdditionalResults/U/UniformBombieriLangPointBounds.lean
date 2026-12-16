/- Reading edition
Project the three bounds in order. Under domination a polynomial vanishes on the K-points
but not all of X. A cover handles the general case, and general type gives a point count.
-/

import P.UniformPoints.P.ProjectiveHeightPointBoundAssembly
set_option autoImplicit false

theorem UniformPointResults.uniform_vanishing_polynomial : UniformPoints2.PointBounds2.Uniform3 := UniformPoints2.PointBoundAssembly.vanishing_cover_and_count.1
theorem UniformPointResults.uniform_lang_cover : UniformPoints2.PointBounds2.Lang2 := UniformPoints2.PointBoundAssembly.vanishing_cover_and_count.2.1
theorem UniformPointResults.uniform_point_count : UniformPoints2.PointBounds2.Count2 := UniformPoints2.PointBoundAssembly.vanishing_cover_and_count.2.2
