module

public section

/-!
# Scalar types at the POSIX boundary

These aliases describe only the machine representation crossing the native
boundary.  Platform constants and all process-guard policy live in Lean.
-/

namespace ProcessGuard.Posix

abbrev Fd := UInt32
abbrev Pid := UInt32
abbrev Pgid := UInt32
abbrev Errno := UInt32
abbrev WaitStatus := UInt32
abbrev SysResult (α : Type) := Except Errno α

/-- An opaque pointer-sized token whose allocation and destruction are paired. -/
abbrev NativeHandle := USize

end ProcessGuard.Posix
