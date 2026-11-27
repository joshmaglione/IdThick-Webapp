// Light or dark: the system's choice until the reader picks one with the
// button, which is then kept in localStorage (the one word "light" or "dark",
// in this browser only; nothing is sent anywhere). A classic script loaded in
// <head>, so a kept choice is applied before the page is first drawn.
(() => {
  const KEY = "theme";
  const root = document.documentElement;
  const media = matchMedia("(prefers-color-scheme: dark)");
  const current = () => root.dataset.theme || (media.matches ? "dark" : "light");

  try {
    const kept = localStorage.getItem(KEY);
    if (kept === "light" || kept === "dark") root.dataset.theme = kept;
  } catch {}                                  // storage blocked: follow the system

  document.addEventListener("DOMContentLoaded", () => {
    const button = document.getElementById("theme");
    if (!button) return;
    const label = () => {
      const other = current() === "dark" ? "light" : "dark";
      button.setAttribute("aria-label", `Switch to ${other} mode`);
      button.title = `Switch to ${other} mode`;
      button.dataset.showing = current();
    };
    label();
    button.addEventListener("click", () => {
      root.dataset.theme = current() === "dark" ? "light" : "dark";
      try { localStorage.setItem(KEY, root.dataset.theme); } catch {}
      label();
    });
    media.addEventListener("change", label);
  });
})();
