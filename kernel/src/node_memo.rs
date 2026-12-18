//! A memo over the store's node or level handles, sized by what a checker visits rather than by the store: the
//! handles are grouped in pages, and a page is allocated when one of its handles is first written. A module that
//! reaches a few regions of a large store holds those pages; one that reaches all of it holds what a vector over the
//! store would, and a directory of an entry per page.

const PAGE: usize = 4096;

/// A total map from the handles below `len` to `T`, `T::default()` where nothing was written.
#[derive(Clone)]
pub(crate) struct NodeMemo<T> {
    len: usize,
    pages: Vec<Option<Vec<T>>>,
}

impl<T> Default for NodeMemo<T> {
    fn default() -> Self {
        Self { len: 0, pages: Vec::new() }
    }
}

impl<T: Copy + Default> NodeMemo<T> {
    /// The handles the memo covers: those below it.
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Cover the handles below `len`.
    pub(crate) fn cover(&mut self, len: usize) {
        if self.len < len {
            self.len = len;
        }
    }

    /// The value at `i`, which the memo covers.
    pub(crate) fn get(&self, i: usize) -> T {
        assert!(i < self.len, "node memo read beyond its handles");
        match self.pages.get(i / PAGE) {
            Some(Some(page)) => page[i % PAGE],
            _ => T::default(),
        }
    }

    /// Write `value` at `i`, which the memo covers, and return what was there.
    pub(crate) fn replace(&mut self, i: usize, value: T) -> T {
        assert!(i < self.len, "node memo write beyond its handles");
        let at = i / PAGE;
        while self.pages.len() <= at {
            self.pages.push(None);
        }
        if self.pages[at].is_none() {
            self.pages[at] = Some(vec![T::default(); PAGE]);
        }
        match &mut self.pages[at] {
            Some(page) => std::mem::replace(&mut page[i % PAGE], value),
            None => unreachable!("the page was just written"),
        }
    }

    /// Forget the handles from `len` on: covered again, they read the default.
    pub(crate) fn truncate(&mut self, len: usize) {
        if len >= self.len {
            return;
        }
        self.len = len;
        // The page holding `len` keeps the handles below it; the pages after it go.
        let at = len / PAGE;
        let keep = if len % PAGE == 0 { at } else { at + 1 };
        self.pages.truncate(keep);
        if len % PAGE != 0 {
            if let Some(Some(page)) = self.pages.get_mut(at) {
                let mut k = len % PAGE;
                while k < PAGE {
                    page[k] = T::default();
                    k += 1;
                }
            }
        }
    }

    /// Forget every handle.
    pub(crate) fn clear(&mut self) {
        self.len = 0;
        self.pages = Vec::new();
    }

}

#[cfg(test)]
include!("../tests/unit/node_memo.rs");
