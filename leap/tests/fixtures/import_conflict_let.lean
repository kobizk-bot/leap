set_option cleanup.letToHave false in
theorem importConflictT : (let x := 1; x = x) := rfl
