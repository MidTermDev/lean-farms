# The backend (server/) as Railway runs it: Node, no dependencies. It imports web/src (market.js, pkg.js) and reads
# checker/envs.json and checker/standards.json, so the image is built from the repository root. No key is put in it or given to it: its one
# secret is CHECKER_TOKEN (the service's variable), and its receipt key is made on the volume at first start.
FROM node:22-slim
WORKDIR /app
COPY server ./server
COPY web/src ./web/src
COPY checker/envs.json ./checker/envs.json
COPY checker/standards.json ./checker/standards.json
ENV NODE_ENV=production
CMD ["node", "server/index.mjs"]
