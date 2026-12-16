module

public section

/-!
# Types at the POSIX boundary

The scalar aliases describe the representation crossing the native boundary.
Opaque types keep native resource identities separate.
-/

namespace ProcessGuard.Posix

abbrev Fd := UInt32
abbrev Pid := UInt32
abbrev Pgid := UInt32
abbrev Errno := UInt32
abbrev WaitStatus := UInt32
abbrev SysResult (α : Type) := Except Errno α

-- Distinct external objects. Each operation borrows its owner, including close.
opaque DirectoryStream : Type := Unit
opaque SpawnFileActions : Type := Unit
opaque SpawnAttributes : Type := Unit
opaque SignalSet : Type := Unit

end ProcessGuard.Posix
