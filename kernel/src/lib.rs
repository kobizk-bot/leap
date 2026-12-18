include!("modules.rs");

/// Whether checking, builtins, literals, quotients or native operations look a declaration of display name `text` up
/// by its spelling (`synthetic::is_tracked_display`): installing or taking back such a declaration can change how the
/// kernel checks others that never mention it.
pub fn is_special_name(text: &str) -> bool {
    synthetic::is_tracked_display(text)
}

#[cfg(test)]
#[path = "../tests/internal/mod.rs"]
mod internal;
