import JS.Verify

namespace EsToolkit

verify_ts "../estoolkit/stubNaN.ts"

open JS.Shallow in
theorem stubNaN.ensures_1 := by
  intro r hr
  unfold stubNaN at hr
  simp only [ts_model, stubNaN.body] at hr
  cases hr
  rfl

end EsToolkit
